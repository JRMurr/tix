// ==============================================================================
// E2E LSP Test Harness
// ==============================================================================
//
// Talks to the server the way an editor does: JSON-RPC messages with LSP
// `Content-Length` framing over an in-memory socket pair. The harness side
// speaks raw JSON (serde_json); `lsp_types` are used only to build params and
// decode results. Only `spawn_server` knows how the server is built and run.
//
// Tasks on the harness side:
// - writer: frames and writes every outgoing message, in order.
// - reader: routes responses to their waiting request by id, buffers
//   notifications (and server→client requests) for `wait_for_*`, and answers
//   server→client requests with defaults so the server never blocks on us.
//   `workspace/configuration` is answered from the client's settings.

use std::collections::{BTreeMap, HashMap};
use std::io;
use std::os::unix::net::UnixStream as StdUnixStream;
use std::path::{Path, PathBuf};
use std::sync::{Arc, Mutex};
use std::time::Duration;

use lang_check::aliases::TypeAliasRegistry;
use lsp_types::*;
use serde::de::DeserializeOwned;
use serde_json::{json, Value};
use tokio::io::{AsyncBufReadExt, AsyncReadExt, AsyncWriteExt, BufReader};
use tokio::net::unix::{OwnedReadHalf, OwnedWriteHalf};
use tokio::net::UnixStream;
use tokio::sync::{mpsc, oneshot};

use tix_lsp::convert::LineIndex;
use tix_lsp::gate::Gate;
use tix_lsp::test_util::{parse_markers, TempProject};

/// Default timeout for waiting on diagnostics: ample margin for CI.
pub const TIMEOUT: Duration = Duration::from_secs(5);

/// `workspace/executeCommand` name for the server's cache introspection.
#[allow(dead_code)]
pub const DEBUG_STATS_COMMAND: &str = "tix.debug.stats";

const CONTENT_LENGTH: &str = "Content-Length";
const PUBLISH_DIAGNOSTICS: &str = "textDocument/publishDiagnostics";

/// Diagnostics model the harness client declares at initialize.
#[allow(dead_code)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ClientDiagnostics {
    /// No `textDocument.diagnostic` capability: the server pushes.
    Push,
    /// Pull diagnostics plus `workspace/diagnostic/refresh` support.
    Pull,
}

/// Settings the client answers `workspace/configuration` from, by section.
/// `None`: the client doesn't declare the capability.
type ClientSettings = Arc<Mutex<Option<Value>>>;

/// Response of [`DEBUG_STATS_COMMAND`].
#[allow(dead_code)]
#[derive(Debug, serde::Deserialize)]
pub struct DebugStats {
    /// Canonical paths of files whose full check result (every expression's
    /// type) is currently held in memory.
    pub checked_files: Vec<PathBuf>,
}

// ==============================================================================
// Server under test
// ==============================================================================

/// Start the server, speaking framed LSP over `stream`.
///
/// The only code that knows the server implementation and its runtime model.
fn spawn_server(
    stream: StdUnixStream,
    registry: TypeAliasRegistry,
    rss_limit_mb: Option<f64>,
    gate: Arc<Gate>,
) {
    use lsp_server::{Connection, Message};
    use std::io::BufReader as StdBufReader;
    use std::net::Shutdown;

    let (to_client, outgoing) = crossbeam_channel::unbounded::<Message>();
    let (incoming, from_client) = crossbeam_channel::unbounded::<Message>();

    let read = stream.try_clone().expect("clone server socket");
    std::thread::spawn(move || {
        let mut reader = StdBufReader::new(read);
        while let Ok(Some(msg)) = Message::read(&mut reader) {
            if incoming.send(msg).is_err() {
                return;
            }
        }
    });

    let mut write = stream;
    std::thread::spawn(move || {
        for msg in outgoing {
            if msg.write(&mut write).is_err() {
                break;
            }
        }
        // Server gone: close the socket so the harness sees EOF.
        let _ = write.shutdown(Shutdown::Both);
    });

    let connection = Connection {
        sender: to_client,
        receiver: from_client,
    };
    std::thread::spawn(move || {
        if let Err(e) = tix_lsp::server::run_gated(connection, registry, rss_limit_mb, gate) {
            eprintln!("server error: {e}");
        }
    });
}

// ==============================================================================
// Transport
// ==============================================================================

/// Requests awaiting a response, keyed by JSON-RPC id.
type Pending = Arc<Mutex<HashMap<i64, oneshot::Sender<Value>>>>;

fn invalid_data(err: impl ToString) -> io::Error {
    io::Error::new(io::ErrorKind::InvalidData, err.to_string())
}

async fn write_message(writer: &mut OwnedWriteHalf, msg: &Value) -> io::Result<()> {
    let body = serde_json::to_vec(msg).map_err(invalid_data)?;
    let header = format!("{CONTENT_LENGTH}: {}\r\n\r\n", body.len());

    writer.write_all(header.as_bytes()).await?;
    writer.write_all(&body).await?;
    writer.flush().await
}

/// Read one framed message. `Ok(None)` on EOF.
async fn read_message(reader: &mut BufReader<OwnedReadHalf>) -> io::Result<Option<Value>> {
    let mut content_length = None;

    loop {
        let mut line = String::new();
        if reader.read_line(&mut line).await? == 0 {
            return Ok(None);
        }

        let line = line.trim_end();
        if line.is_empty() {
            break;
        }

        let Some((name, value)) = line.split_once(':') else {
            return Err(invalid_data(format!("malformed header: {line}")));
        };
        if name.eq_ignore_ascii_case(CONTENT_LENGTH) {
            content_length = Some(value.trim().parse::<usize>().map_err(invalid_data)?);
        }
    }

    let len = content_length.ok_or_else(|| invalid_data("missing Content-Length"))?;
    let mut body = vec![0; len];
    reader.read_exact(&mut body).await?;

    serde_json::from_slice(&body)
        .map(Some)
        .map_err(invalid_data)
}

async fn writer_loop(mut writer: OwnedWriteHalf, mut outbox: mpsc::UnboundedReceiver<Value>) {
    while let Some(msg) = outbox.recv().await {
        if write_message(&mut writer, &msg).await.is_err() {
            return;
        }
    }
}

async fn reader_loop(
    read: OwnedReadHalf,
    pending: Pending,
    outbox: mpsc::UnboundedSender<Value>,
    notifs: mpsc::UnboundedSender<Value>,
    settings: ClientSettings,
    closed: oneshot::Sender<()>,
) {
    let mut reader = BufReader::new(read);
    while let Ok(Some(msg)) = read_message(&mut reader).await {
        route(msg, &pending, &outbox, &notifs, &settings);
    }

    // Server gone: fail outstanding requests instead of hanging them.
    pending.lock().unwrap().clear();
    let _ = closed.send(());
}

fn route(
    msg: Value,
    pending: &Pending,
    outbox: &mpsc::UnboundedSender<Value>,
    notifs: &mpsc::UnboundedSender<Value>,
    settings: &ClientSettings,
) {
    let method = msg.get("method").and_then(Value::as_str);

    match (method, msg.get("id")) {
        (Some(method), Some(id)) => {
            let settings = settings.lock().unwrap().clone().unwrap_or(Value::Null);
            let result = client_reply(method, &msg["params"], &settings);
            let _ = outbox.send(json!({ "jsonrpc": "2.0", "id": id, "result": result }));
            // Buffered too, so tests can observe e.g. diagnostic refreshes.
            let _ = notifs.send(msg);
        }
        (Some(_), None) => {
            let _ = notifs.send(msg);
        }
        (None, Some(id)) => {
            let waiter = id
                .as_i64()
                .and_then(|id| pending.lock().unwrap().remove(&id));
            if let Some(waiter) = waiter {
                let _ = waiter.send(msg);
            }
        }
        // Neither request, notification nor response; nothing to do.
        (None, None) => {}
    }
}

/// Default answer to a server→client request.
fn client_reply(method: &str, params: &Value, settings: &Value) -> Value {
    match method {
        // Each requested section's settings; `null` for one the client lacks.
        "workspace/configuration" => {
            let items = params["items"].as_array().map_or(&[][..], Vec::as_slice);
            let section = |item: &Value| {
                let name = item["section"].as_str().unwrap_or_default();
                settings.get(name).cloned().unwrap_or(Value::Null)
            };
            Value::Array(items.iter().map(section).collect())
        }
        // client/registerCapability, window/workDoneProgress/create, ...
        _ => Value::Null,
    }
}

fn message(id: Option<i64>, method: &str, params: Value) -> Value {
    let mut msg = json!({ "jsonrpc": "2.0", "method": method });
    if let Some(id) = id {
        msg["id"] = id.into();
    }
    if !params.is_null() {
        msg["params"] = params;
    }
    msg
}

fn as_diagnostics(msg: &Value) -> Option<PublishDiagnosticsParams> {
    if msg["method"] != PUBLISH_DIAGNOSTICS {
        return None;
    }
    serde_json::from_value(msg["params"].clone()).ok()
}

fn file_uri(path: &Path) -> Url {
    Url::from_file_path(path).unwrap()
}

fn position_params(uri: &Url, line: u32, character: u32) -> Value {
    json!({
        "textDocument": { "uri": uri.as_str() },
        "position": { "line": line, "character": character }
    })
}

fn range_json(range: Range) -> Value {
    json!({
        "start": { "line": range.start.line, "character": range.start.character },
        "end": { "line": range.end.line, "character": range.end.character }
    })
}

// ==============================================================================
// Harness
// ==============================================================================

#[allow(dead_code)]
pub struct LspTestHarness {
    /// Messages to frame and write to the server.
    outbox: mpsc::UnboundedSender<Value>,
    pending: Pending,
    /// Buffered server→client notifications.
    notif_rx: mpsc::UnboundedReceiver<Value>,
    /// Fires when the server closes the connection.
    closed: Option<oneshot::Receiver<()>>,
    next_id: i64,
    /// Last sent version per open document.
    versions: HashMap<Url, i32>,
    pub workspace: TempProject,
    /// Holds inference of files containing `HOLD_MARKER`.
    gate: Arc<Gate>,
    /// The server's `initialize` response.
    pub init_result: Value,
    settings: ClientSettings,
}

#[allow(dead_code)]
impl LspTestHarness {
    /// Create a harness with default stubs and the given initial files.
    pub async fn new(files: &[(&str, &str)]) -> Self {
        Self::with_options(files, true).await
    }

    /// Create a harness with control over stub loading.
    ///
    /// When `no_default_stubs` is true, built-in nixpkgs stubs are not loaded
    /// (faster, but hover results won't show lib types).
    pub async fn with_options(files: &[(&str, &str)], no_default_stubs: bool) -> Self {
        let registry = if no_default_stubs {
            TypeAliasRegistry::new()
        } else {
            TypeAliasRegistry::with_builtins()
        };

        Self::start(
            TempProject::new(files),
            registry,
            None,
            ClientDiagnostics::Push,
        )
        .await
    }

    /// Create a harness whose client declares the given diagnostics model.
    pub async fn with_diagnostics(files: &[(&str, &str)], mode: ClientDiagnostics) -> Self {
        Self::start(
            TempProject::new(files),
            TypeAliasRegistry::new(),
            None,
            mode,
        )
        .await
    }

    /// Create a harness whose registry `make_registry` builds from the
    /// workspace root (e.g. to register `@source` roots inside it).
    pub async fn with_registry(
        files: &[(&str, &str)],
        make_registry: impl FnOnce(&Path) -> TypeAliasRegistry,
    ) -> Self {
        let workspace = TempProject::new(files);
        let registry = make_registry(&workspace.root_dir());
        Self::start(workspace, registry, None, ClientDiagnostics::Push).await
    }

    /// Create a harness whose inferences bail once RSS exceeds `rss_limit_mb`.
    pub async fn with_rss_limit(files: &[(&str, &str)], rss_limit_mb: f64) -> Self {
        Self::start(
            TempProject::new(files),
            TypeAliasRegistry::new(),
            Some(rss_limit_mb),
            ClientDiagnostics::Push,
        )
        .await
    }

    /// Create a harness rooted at an existing directory (e.g. nixpkgs lib/).
    ///
    /// Loads built-in stubs so lib type annotations are available. The
    /// directory is NOT deleted on drop — we don't own it.
    pub async fn with_root(root: PathBuf) -> Self {
        Self::with_root_diagnostics(root, ClientDiagnostics::Push).await
    }

    /// Like [`Self::with_root`], with the given client diagnostics model.
    pub async fn with_root_diagnostics(root: PathBuf, mode: ClientDiagnostics) -> Self {
        Self::start(
            TempProject::from_existing(root),
            TypeAliasRegistry::with_builtins(),
            None,
            mode,
        )
        .await
    }

    /// Connect to a fresh server and run the initialize handshake.
    async fn start(
        workspace: TempProject,
        registry: TypeAliasRegistry,
        rss_limit_mb: Option<f64>,
        diagnostics: ClientDiagnostics,
    ) -> Self {
        Self::start_with(
            workspace,
            registry,
            rss_limit_mb,
            diagnostics,
            Value::Null,
            None,
        )
        .await
    }

    /// Create a harness whose client sends `init_options` as
    /// `initializationOptions`, with `registry`.
    pub async fn with_init_options(
        files: &[(&str, &str)],
        registry: TypeAliasRegistry,
        init_options: Value,
    ) -> Self {
        Self::start_with(
            TempProject::new(files),
            registry,
            None,
            ClientDiagnostics::Push,
            init_options,
            None,
        )
        .await
    }

    /// Create a harness whose client sends `init_options` and answers
    /// `workspace/configuration` from `settings` (section name → value).
    pub async fn with_client_settings(
        files: &[(&str, &str)],
        init_options: Value,
        settings: Value,
    ) -> Self {
        Self::start_with(
            TempProject::new(files),
            TypeAliasRegistry::new(),
            None,
            ClientDiagnostics::Push,
            init_options,
            Some(settings),
        )
        .await
    }

    async fn start_with(
        workspace: TempProject,
        registry: TypeAliasRegistry,
        rss_limit_mb: Option<f64>,
        diagnostics: ClientDiagnostics,
        init_options: Value,
        settings: Option<Value>,
    ) -> Self {
        let (client_end, server_end) = StdUnixStream::pair().expect("socket pair");
        let gate = Arc::new(Gate::default());
        spawn_server(server_end, registry, rss_limit_mb, Arc::clone(&gate));

        client_end
            .set_nonblocking(true)
            .expect("client socket nonblocking");
        let (read, write) = UnixStream::from_std(client_end)
            .expect("wrap client socket")
            .into_split();

        let (outbox, outbox_rx) = mpsc::unbounded_channel();
        let (notif_tx, notif_rx) = mpsc::unbounded_channel();
        let (closed_tx, closed_rx) = oneshot::channel();
        let pending = Pending::default();
        let pulls_configuration = settings.is_some();
        let settings: ClientSettings = Arc::new(Mutex::new(settings));

        tokio::spawn(writer_loop(write, outbox_rx));
        tokio::spawn(reader_loop(
            read,
            pending.clone(),
            outbox.clone(),
            notif_tx,
            Arc::clone(&settings),
            closed_tx,
        ));

        let mut harness = LspTestHarness {
            outbox,
            pending,
            notif_rx,
            closed: Some(closed_rx),
            next_id: 1,
            versions: HashMap::new(),
            workspace,
            gate,
            init_result: Value::Null,
            settings,
        };

        let root_uri = file_uri(&harness.workspace.root_dir());
        let mut capabilities = match diagnostics {
            ClientDiagnostics::Push => json!({}),
            ClientDiagnostics::Pull => json!({
                "textDocument": { "diagnostic": { "dynamicRegistration": false } },
                "workspace": { "diagnostics": { "refreshSupport": true } },
            }),
        };
        if pulls_configuration {
            capabilities["workspace"]["configuration"] = true.into();
        }
        let init = json!({
            "capabilities": capabilities,
            "rootUri": root_uri.as_str(),
            "initializationOptions": init_options,
        });
        harness.init_result = harness
            .request("initialize", init)
            .await
            .expect("initialize failed");
        harness.notify("initialized", json!({}));

        harness
    }

    // ==========================================================================
    // JSON-RPC
    // ==========================================================================

    fn send(&self, msg: Value) {
        self.outbox.send(msg).expect("writer task gone");
    }

    fn notify(&self, method: &str, params: Value) {
        self.send(message(None, method, params));
    }

    /// Send a request without waiting. Returns its id and the receiver of the
    /// raw response message.
    pub fn start_request(
        &mut self,
        method: &str,
        params: Value,
    ) -> (i64, oneshot::Receiver<Value>) {
        let id = self.next_id;
        self.next_id += 1;

        let (tx, rx) = oneshot::channel();
        self.pending.lock().unwrap().insert(id, tx);
        self.send(message(Some(id), method, params));
        (id, rx)
    }

    /// Replace the settings `workspace/configuration` is answered from.
    pub fn set_client_settings(&self, settings: Value) {
        *self.settings.lock().unwrap() = Some(settings);
    }

    /// Send `$/cancelRequest` for a request started with `start_request`.
    pub fn cancel_request(&self, id: i64) {
        self.notify("$/cancelRequest", json!({ "id": id }));
    }

    /// `TextDocumentPositionParams` JSON for a workspace file.
    pub fn position(&self, name: &str, line: u32, character: u32) -> Value {
        position_params(&self.uri(name), line, character)
    }

    /// Send a request and await its response. `Err` carries the JSON-RPC
    /// error message.
    pub async fn request(&mut self, method: &str, params: Value) -> Result<Value, String> {
        let (_, rx) = self.start_request(method, params);
        let mut resp = rx
            .await
            .map_err(|_| format!("connection closed before {method} response"))?;

        if let Some(err) = resp.get("error") {
            return Err(err["message"]
                .as_str()
                .unwrap_or("unknown error")
                .to_owned());
        }
        Ok(resp["result"].take())
    }

    /// Send a request and decode its result. `None` on error, `null` result,
    /// or a result that doesn't decode as `T`.
    async fn query<T: DeserializeOwned>(&mut self, method: &str, params: Value) -> Option<T> {
        let value = self.request(method, params).await.ok()?;
        serde_json::from_value(value).ok()
    }

    fn uri(&self, name: &str) -> Url {
        file_uri(&self.workspace.path(name))
    }

    // ==========================================================================
    // Gate
    // ==========================================================================

    /// Wait until `count` holds (inference of a `HOLD_MARKER` file, or
    /// `tix.debug.hold`) have started in total. Panics after `TIMEOUT`.
    pub async fn wait_held(&self, count: usize) {
        let gate = Arc::clone(&self.gate);
        let held = tokio::task::spawn_blocking(move || gate.wait_held(count, TIMEOUT))
            .await
            .expect("gate wait task");
        assert!(held, "{count} holds not reached within {TIMEOUT:?}");
    }

    /// Let held work run to completion, now and from here on.
    pub fn release(&self) {
        self.gate.release();
    }

    // ==========================================================================
    // Document lifecycle
    // ==========================================================================

    /// Open a file by absolute path (for use with `from_existing` workspaces).
    pub async fn open_abs(&mut self, abs_path: &Path) {
        let uri = file_uri(abs_path);
        let text = std::fs::read_to_string(abs_path).expect("read file for didOpen");
        let version = 1;
        self.versions.insert(uri.clone(), version);

        self.notify(
            "textDocument/didOpen",
            json!({
                "textDocument": {
                    "uri": uri.as_str(),
                    "languageId": "nix",
                    "version": version,
                    "text": text,
                }
            }),
        );
    }

    /// Open a file (reads content from the TempProject on disk).
    pub async fn open(&mut self, name: &str) {
        let path = self.workspace.path(name);
        self.open_abs(&path).await;
    }

    /// Open a file and wait for its initial diagnostics. Convenience for the
    /// common `open() + wait_for_diagnostics()` pattern.
    pub async fn open_and_wait(&mut self, name: &str) -> Option<PublishDiagnosticsParams> {
        self.open(name).await;
        self.wait_for_diagnostics(name, TIMEOUT).await
    }

    /// Send a full-text change for a file. Also writes the new text to disk
    /// so that `markers()` reads the updated content.
    pub async fn edit(&mut self, name: &str, new_text: &str) {
        self.workspace.write_file(name, new_text);
        let uri = self.uri(name);

        let version = self.versions.entry(uri.clone()).or_insert(1);
        *version += 1;
        let version = *version;

        self.notify(
            "textDocument/didChange",
            json!({
                "textDocument": { "uri": uri.as_str(), "version": version },
                "contentChanges": [{ "text": new_text }]
            }),
        );
    }

    /// Close a file.
    pub async fn close(&mut self, name: &str) {
        let uri = self.uri(name);
        self.versions.remove(&uri);

        self.notify(
            "textDocument/didClose",
            json!({ "textDocument": { "uri": uri.as_str() } }),
        );
    }

    // ==========================================================================
    // LSP requests
    // ==========================================================================

    /// Hover at a position in a file given by absolute path.
    pub async fn hover_abs(&mut self, abs_path: &Path, line: u32, character: u32) -> Option<Hover> {
        let params = position_params(&file_uri(abs_path), line, character);
        self.query("textDocument/hover", params).await
    }

    /// Completions at a position in a file given by absolute path.
    pub async fn complete_abs(
        &mut self,
        abs_path: &Path,
        line: u32,
        character: u32,
    ) -> Option<CompletionResponse> {
        let params = position_params(&file_uri(abs_path), line, character);
        self.query("textDocument/completion", params).await
    }

    /// Hover at a given line/character position.
    pub async fn hover(&mut self, name: &str, line: u32, character: u32) -> Option<Hover> {
        let path = self.workspace.path(name);
        self.hover_abs(&path, line, character).await
    }

    /// Request completions at a given line/character position.
    pub async fn complete(
        &mut self,
        name: &str,
        line: u32,
        character: u32,
    ) -> Option<CompletionResponse> {
        let path = self.workspace.path(name);
        self.complete_abs(&path, line, character).await
    }

    /// Resolve a completion item (`completionItem/resolve`).
    pub async fn resolve_completion(&mut self, item: &CompletionItem) -> Option<CompletionItem> {
        let params = serde_json::to_value(item).expect("serialize completion item");
        self.query("completionItem/resolve", params).await
    }

    /// Go-to-type-definition at a given line/character position.
    pub async fn goto_type_def(
        &mut self,
        name: &str,
        line: u32,
        character: u32,
    ) -> Option<GotoDefinitionResponse> {
        let params = position_params(&self.uri(name), line, character);
        self.query("textDocument/typeDefinition", params).await
    }

    /// Go-to-definition at a given line/character position.
    pub async fn goto_def(
        &mut self,
        name: &str,
        line: u32,
        character: u32,
    ) -> Option<GotoDefinitionResponse> {
        let params = position_params(&self.uri(name), line, character);
        self.query("textDocument/definition", params).await
    }

    /// Find references at a given line/character position.
    pub async fn references(
        &mut self,
        name: &str,
        line: u32,
        character: u32,
        include_declaration: bool,
    ) -> Option<Vec<Location>> {
        let mut params = position_params(&self.uri(name), line, character);
        params["context"] = json!({ "includeDeclaration": include_declaration });
        self.query("textDocument/references", params).await
    }

    /// Prepare rename at a given position (validates rename is possible).
    pub async fn prepare_rename(
        &mut self,
        name: &str,
        line: u32,
        character: u32,
    ) -> Option<PrepareRenameResponse> {
        let params = position_params(&self.uri(name), line, character);
        self.query("textDocument/prepareRename", params).await
    }

    /// Rename a symbol at a given position.
    pub async fn rename(
        &mut self,
        name: &str,
        line: u32,
        character: u32,
        new_name: &str,
    ) -> Option<WorkspaceEdit> {
        let mut params = position_params(&self.uri(name), line, character);
        params["newName"] = new_name.into();
        self.query("textDocument/rename", params).await
    }

    /// Signature help at a given position.
    pub async fn signature_help(
        &mut self,
        name: &str,
        line: u32,
        character: u32,
    ) -> Option<SignatureHelp> {
        let params = position_params(&self.uri(name), line, character);
        self.query("textDocument/signatureHelp", params).await
    }

    /// Document highlight at a given position.
    pub async fn document_highlight(
        &mut self,
        name: &str,
        line: u32,
        character: u32,
    ) -> Option<Vec<DocumentHighlight>> {
        let params = position_params(&self.uri(name), line, character);
        self.query("textDocument/documentHighlight", params).await
    }

    /// Document symbols for a file.
    pub async fn document_symbols(&mut self, name: &str) -> Option<DocumentSymbolResponse> {
        let params = json!({ "textDocument": { "uri": self.uri(name).as_str() } });
        self.query("textDocument/documentSymbol", params).await
    }

    /// Semantic tokens for a file.
    pub async fn semantic_tokens(&mut self, name: &str) -> Option<SemanticTokensResult> {
        let params = json!({ "textDocument": { "uri": self.uri(name).as_str() } });
        self.query("textDocument/semanticTokens/full", params).await
    }

    /// `tix/embeddedRegions` for a file, as JSON.
    pub async fn embedded_regions(&mut self, name: &str) -> Value {
        let params = json!({ "textDocument": { "uri": self.uri(name).as_str() } });
        self.request("tix/embeddedRegions", params)
            .await
            .expect("tix/embeddedRegions")
    }

    /// Document links for a file.
    pub async fn document_links(&mut self, name: &str) -> Option<Vec<DocumentLink>> {
        let params = json!({ "textDocument": { "uri": self.uri(name).as_str() } });
        self.query("textDocument/documentLink", params).await
    }

    /// Folding ranges for a file.
    pub async fn folding_ranges(&mut self, name: &str) -> Option<Vec<FoldingRange>> {
        let params = json!({ "textDocument": { "uri": self.uri(name).as_str() } });
        self.query("textDocument/foldingRange", params).await
    }

    /// Format a document.
    pub async fn formatting(&mut self, name: &str) -> Option<Vec<TextEdit>> {
        let params = json!({
            "textDocument": { "uri": self.uri(name).as_str() },
            "options": { "tabSize": 2, "insertSpaces": true }
        });
        self.query("textDocument/formatting", params).await
    }

    /// Inlay hints for a range in a file.
    pub async fn inlay_hints(&mut self, name: &str, range: Range) -> Option<Vec<InlayHint>> {
        let params = json!({
            "textDocument": { "uri": self.uri(name).as_str() },
            "range": range_json(range)
        });
        self.query("textDocument/inlayHint", params).await
    }

    /// Selection ranges for multiple positions in a file.
    pub async fn selection_range(
        &mut self,
        name: &str,
        positions: &[Position],
    ) -> Option<Vec<SelectionRange>> {
        let positions: Vec<_> = positions
            .iter()
            .map(|p| json!({ "line": p.line, "character": p.character }))
            .collect();

        let params = json!({
            "textDocument": { "uri": self.uri(name).as_str() },
            "positions": positions
        });
        self.query("textDocument/selectionRange", params).await
    }

    /// Code actions for a range in a file.
    pub async fn code_actions(
        &mut self,
        name: &str,
        range: Range,
        diagnostics: Vec<Diagnostic>,
    ) -> Option<CodeActionResponse> {
        let params = json!({
            "textDocument": { "uri": self.uri(name).as_str() },
            "range": range_json(range),
            "context": { "diagnostics": diagnostics }
        });
        self.query("textDocument/codeAction", params).await
    }

    /// Workspace symbols matching a query.
    #[allow(deprecated)] // SymbolInformation has deprecated fields
    pub async fn workspace_symbols(&mut self, query: &str) -> Option<Vec<SymbolInformation>> {
        self.query("workspace/symbol", json!({ "query": query }))
            .await
    }

    // ==========================================================================
    // Workspace
    // ==========================================================================

    /// Overwrite a file on disk and notify the server via
    /// `workspace/didChangeWatchedFiles`, as an editor's file watcher would.
    pub async fn change_on_disk(&mut self, name: &str, new_text: &str) {
        self.workspace.write_file(name, new_text);
        let uri = self.uri(name);

        self.notify(
            "workspace/didChangeWatchedFiles",
            json!({ "changes": [{ "uri": uri.as_str(), "type": FileChangeType::CHANGED }] }),
        );
    }

    /// Send new editor settings (`workspace/didChangeConfiguration`).
    pub fn change_configuration(&self, settings: Value) {
        self.notify(
            "workspace/didChangeConfiguration",
            json!({ "settings": settings }),
        );
    }

    /// Create a file on disk and report it as created via
    /// `workspace/didChangeWatchedFiles`.
    pub async fn create_on_disk(&mut self, name: &str, text: &str) {
        self.workspace.write_file(name, text);
        let uri = self.uri(name);

        self.notify(
            "workspace/didChangeWatchedFiles",
            json!({ "changes": [{ "uri": uri.as_str(), "type": FileChangeType::CREATED }] }),
        );
    }

    /// Query the server's cache stats via the `tix.debug.stats` command.
    /// Returns `Err` with the JSON-RPC error message if the server rejects it.
    pub async fn debug_stats(&mut self) -> Result<DebugStats, String> {
        let params = json!({ "command": DEBUG_STATS_COMMAND, "arguments": [] });
        let value = self.request("workspace/executeCommand", params).await?;
        serde_json::from_value::<DebugStats>(value).map_err(|e| e.to_string())
    }

    // ==========================================================================
    // Diagnostics
    // ==========================================================================

    /// Wait for `publishDiagnostics` for a file given by absolute path.
    /// Skips non-matching notifications (e.g. `window/logMessage`, diagnostics
    /// for other files). Returns `None` on timeout.
    pub async fn wait_for_diagnostics_abs(
        &mut self,
        abs_path: &Path,
        timeout: Duration,
    ) -> Option<PublishDiagnosticsParams> {
        let expected_uri = file_uri(abs_path);
        let deadline = tokio::time::Instant::now() + timeout;

        loop {
            let msg = tokio::time::timeout_at(deadline, self.notif_rx.recv())
                .await
                .ok()??;

            let Some(params) = as_diagnostics(&msg) else {
                continue;
            };
            if params.uri == expected_uri {
                return Some(params);
            }
        }
    }

    /// Wait for a `publishDiagnostics` notification for the given file.
    pub async fn wait_for_diagnostics(
        &mut self,
        name: &str,
        timeout: Duration,
    ) -> Option<PublishDiagnosticsParams> {
        let path = self.workspace.path(name);
        self.wait_for_diagnostics_abs(&path, timeout).await
    }

    /// Pull diagnostics (`textDocument/diagnostic`) for a file.
    pub async fn pull_diagnostics(
        &mut self,
        name: &str,
        previous_result_id: Option<&str>,
    ) -> Option<DocumentDiagnosticReport> {
        let params = json!({
            "textDocument": { "uri": self.uri(name).as_str() },
            "previousResultId": previous_result_id,
        });
        self.query("textDocument/diagnostic", params).await
    }

    /// Wait for a server→client request with the given method. Skips other
    /// buffered messages. `false` on timeout.
    pub async fn wait_for_server_request(&mut self, method: &str, timeout: Duration) -> bool {
        let deadline = tokio::time::Instant::now() + timeout;
        loop {
            let Ok(Some(msg)) = tokio::time::timeout_at(deadline, self.notif_rx.recv()).await
            else {
                return false;
            };
            if msg["method"] == method && msg.get("id").is_some() {
                return true;
            }
        }
    }

    /// Non-blocking drain of all buffered notifications. Returns all
    /// `publishDiagnostics` params found.
    pub fn drain_diagnostics(&mut self) -> Vec<PublishDiagnosticsParams> {
        let mut result = Vec::new();
        while let Ok(msg) = self.notif_rx.try_recv() {
            result.extend(as_diagnostics(&msg));
        }
        result
    }

    // ==========================================================================
    // Markers
    // ==========================================================================

    /// Parse `# ^<num>` markers from a file and return `BTreeMap<u32, Position>`.
    ///
    /// Reads the file from disk, calls `parse_markers()` to get byte offsets,
    /// then maps each offset through `LineIndex` to get LSP positions.
    pub fn markers(&self, name: &str) -> BTreeMap<u32, Position> {
        let text = self.workspace.read_file(name);
        let byte_offsets = parse_markers(&text);
        let line_index = LineIndex::new(text.as_str());

        byte_offsets
            .into_iter()
            .map(|(id, offset)| (id, line_index.position(offset)))
            .collect()
    }

    // ==========================================================================
    // Shutdown
    // ==========================================================================

    /// Send shutdown + exit and wait for the server to close the connection.
    /// Call this at the end of each test for clean teardown.
    pub async fn shutdown(&mut self) {
        self.release();
        let _ = self.request("shutdown", Value::Null).await;
        self.notify("exit", Value::Null);

        let Some(closed) = self.closed.take() else {
            return;
        };
        let _ = tokio::time::timeout(TIMEOUT, closed).await;
    }
}

impl Drop for LspTestHarness {
    /// A failed test must not leave worker threads held.
    fn drop(&mut self) {
        self.release();
    }
}
