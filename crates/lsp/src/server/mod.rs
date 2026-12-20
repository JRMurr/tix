// ==============================================================================
// LSP server: main loop over the salsa database
// ==============================================================================
//
// Modeled on rust-analyzer and ty. One main thread owns the `TixDatabase` and
// `select!`s over two channels:
//
// - client messages (lsp-server `Connection`): notifications that change
//   inputs (didOpen/didChange/didClose, watched files, configuration) are
//   applied right here. A write cancels every running query on other
//   threads and waits for their database handles to drop.
// - tasks from workers: responses, retries of cancelled requests,
//   diagnostics, finished stub generation.
//
// Requests run on a worker pool (`scheduler`), each against its own clone
// of the database. A clone whose queries are cancelled unwinds with
// `salsa::Cancelled`: retriable requests are re-dispatched, others answer
// ContentModified. Other panics answer InternalError; the server survives.
//
// Diagnostics are pushed: 50 ms after the last input change
// (`DIAGNOSTICS_DEBOUNCE`), one job computes `diagnostics(file)` for every
// open file and the main loop publishes those that changed. Input changes
// bump a generation counter, so results from before a change are dropped.
// Clients that support pull diagnostics get those instead (`pull_diags`).

mod handlers;
mod pull_diags;
mod scheduler;

use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::Arc;
use std::time::{Duration, Instant};

use crossbeam_channel::{select, unbounded, Receiver, Sender};
use lang_check::aliases::TypeAliasRegistry;
use lsp_server::{
    Connection, ErrorCode, Message, Notification, ProtocolError, Request, RequestId, Response,
};
use lsp_types::notification::{
    Cancel, DidChangeConfiguration, DidChangeTextDocument, DidChangeWatchedFiles,
    DidCloseTextDocument, DidOpenTextDocument, DidSaveTextDocument, LogMessage,
    Notification as LspNotification, PublishDiagnostics,
};
use lsp_types::request::{self as req, Request as LspRequest};
use lsp_types::*;
use rustc_hash::FxHashMap as HashMap;
use serde::de::DeserializeOwned;

use crate::config::{DiagnosticsConfig, TixConfig};
use crate::db::TixDatabase;
use crate::embedded::protocol::{self as embedded, EmbeddedRegions};
use handlers::{uri_to_path, Ctx};
use pull_diags::{PullState, Scope};
use scheduler::{guarded, Failure, Lane, Pool};
use tix_project::config::{rooted, ProjectConfig, StubGeneration};
use tix_project::store_stubs::GeneratedStubs;

/// The client settings section tix reads (`workspace/configuration`).
const SETTINGS_SECTION: &str = "tix";

/// `workspace/executeCommand`: canonical paths of files whose full check
/// result is in memory.
pub const DEBUG_STATS_COMMAND: &str = "tix.debug.stats";

/// `workspace/executeCommand`: salsa memo counts/sizes and process RSS.
pub const DEBUG_MEMORY_COMMAND: &str = "tix.debug.memory";

/// `workspace/executeCommand`: always panics (test builds only).
#[cfg(feature = "test_support")]
pub const DEBUG_PANIC_COMMAND: &str = "tix.debug.panic";

/// `workspace/executeCommand [uri]`: a handler whose feature phase blocks
/// until the gate is released (test builds only).
#[cfg(feature = "test_support")]
pub const DEBUG_HOLD_COMMAND: &str = "tix.debug.hold";

/// Registration id of the file watchers.
const WATCHERS_REGISTRATION_ID: &str = "tix-watched-files";

/// Files whose changes the server needs to see.
const WATCHED_GLOBS: [&str; 3] = ["**/*.nix", "**/tix.toml", "**/*.tix"];

const PROJECT_CONFIG_FILE: &str = "tix.toml";
const STUB_EXTENSION: &str = "tix";
const NIX_EXTENSION: &str = "nix";

/// Upper bound on workers serving the normal lane. Each running check can
/// hold a large inference, so more threads mostly buy memory.
const MAX_NORMAL_WORKERS: usize = 4;

/// Quiet period after an input change before diagnostics are computed, so
/// back-to-back notifications (open then edit) publish once.
const DIAGNOSTICS_DEBOUNCE: Duration = Duration::from_millis(50);

/// Run the server on `connection` until the client sends `exit`.
pub fn run(
    connection: Connection,
    registry: TypeAliasRegistry,
    rss_limit_mb: Option<f64>,
) -> Result<(), Box<dyn std::error::Error + Send + Sync>> {
    let server = Server::new(connection.sender.clone(), registry, rss_limit_mb);
    serve(connection, server)
}

/// [`run`] with `gate` holding marked inference and `tix.debug.hold`.
#[cfg(feature = "test_support")]
pub fn run_gated(
    connection: Connection,
    registry: TypeAliasRegistry,
    rss_limit_mb: Option<f64>,
    gate: Arc<crate::gate::Gate>,
) -> Result<(), Box<dyn std::error::Error + Send + Sync>> {
    let mut server = Server::new(connection.sender.clone(), registry, rss_limit_mb);
    server.db.set_gate(gate);
    serve(connection, server)
}

fn serve(
    connection: Connection,
    mut server: Server,
) -> Result<(), Box<dyn std::error::Error + Send + Sync>> {
    let (init_id, init_params) = connection.initialize_start()?;

    server.pull = PullState::negotiate(&init_params["capabilities"]);
    let params: InitializeParams = serde_json::from_value(init_params)
        .map_err(|e| format!("invalid initialize params: {e}"))?;

    let result = server.initialize(params);
    let result = serde_json::to_value(result).expect("InitializeResult serializes");
    connection.initialize_finish(init_id, result)?;
    server.initialized();

    server.main_loop(&connection)?;
    Ok(())
}

/// Messages from workers and background threads to the main loop.
enum Task {
    Respond(Response),
    /// A retriable request whose snapshot was cancelled.
    Retry(Request),
    Diagnostics(FileDiagnostics),
    StubsGenerated(Result<GeneratedStubs, String>),
}

struct FileDiagnostics {
    generation: u64,
    path: PathBuf,
    version: i32,
    diagnostics: Arc<Vec<Diagnostic>>,
}

/// Whether a request whose snapshot was cancelled is run again.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Retry {
    Yes,
    No,
}

struct OpenFile {
    /// The client's URI, echoed back when publishing.
    uri: Url,
    version: i32,
    /// Generation of the last open or change; orders diagnostics.
    changed: u64,
}

/// Open files with their versions, most recently changed first, so the
/// file being edited gets its diagnostics first.
fn by_recency(open: &HashMap<PathBuf, OpenFile>) -> Vec<(PathBuf, i32)> {
    let mut files: Vec<_> = open.iter().collect();
    files.sort_unstable_by_key(|(_, open)| std::cmp::Reverse(open.changed));
    files
        .into_iter()
        .map(|(path, open)| (path.clone(), open.version))
        .collect()
}

struct Project {
    config: ProjectConfig,
    dir: PathBuf,
}

struct Server {
    client: Sender<Message>,
    db: TixDatabase,
    /// Registry before editor, project and generated stubs are layered on.
    base_registry: TypeAliasRegistry,
    editor: TixConfig,
    root: Option<PathBuf>,
    project: Option<Project>,
    generated: Option<GeneratedStubs>,
    stub_generation: StubGeneration,
    /// The client supports dynamic `didChangeWatchedFiles` registration.
    watch_files: bool,
    /// The client answers `workspace/configuration`.
    pull_settings: bool,
    /// The settings pull awaiting its answer.
    settings_request: Option<RequestId>,
    /// `Some` when the client pulls diagnostics; `None` means push.
    pull: Option<PullState>,

    open: HashMap<PathBuf, OpenFile>,
    /// Last published (version, diagnostics) per open file.
    published: HashMap<PathBuf, (i32, Arc<Vec<Diagnostic>>)>,
    /// Bumped on every input change; diagnostics from older ones are stale.
    generation: u64,
    /// When to compute diagnostics: `DIAGNOSTICS_DEBOUNCE` after the last
    /// input change. `None` when they are current.
    diagnostics_due: Option<Instant>,

    /// In-flight requests. The flag tells a queued job it was cancelled.
    requests: HashMap<RequestId, Arc<AtomicBool>>,
    pool: Pool,
    tasks: Sender<Task>,
    task_rx: Receiver<Task>,
    next_request_id: i32,
}

impl Server {
    fn new(
        client: Sender<Message>,
        registry: TypeAliasRegistry,
        rss_limit_mb: Option<f64>,
    ) -> Self {
        let (tasks, task_rx) = unbounded();
        let workers = std::thread::available_parallelism()
            .map_or(1, |n| n.get().saturating_sub(1))
            .clamp(1, MAX_NORMAL_WORKERS);

        Self {
            client,
            db: TixDatabase::new(registry.clone()).with_rss_limit(rss_limit_mb),
            base_registry: registry,
            editor: TixConfig::default(),
            root: None,
            project: None,
            generated: None,
            stub_generation: StubGeneration::Settled,
            watch_files: false,
            pull_settings: false,
            settings_request: None,
            pull: None,
            open: HashMap::default(),
            published: HashMap::default(),
            generation: 0,
            diagnostics_due: None,
            requests: HashMap::default(),
            pool: Pool::new(workers),
            tasks,
            task_rx,
            next_request_id: 0,
        }
    }

    // -------------------------------------------------------------------------
    // Lifecycle
    // -------------------------------------------------------------------------

    fn initialize(&mut self, params: InitializeParams) -> InitializeResult {
        if let Some(root_uri) = &params.root_uri {
            log::info!("Workspace root: {}", root_uri.as_str());
        }
        if let Some(info) = &params.client_info {
            let version = info
                .version
                .as_deref()
                .map_or(String::new(), |v| format!(" v{v}"));
            log::info!("Client: {}{version}", info.name);
        }

        if let Some(opts) = params.initialization_options {
            match serde_json::from_value::<TixConfig>(opts) {
                Ok(config) => {
                    if !config.stubs.is_empty() {
                        log::info!("Editor provided {} stub path(s)", config.stubs.len());
                    }
                    self.editor = config;
                }
                Err(e) => log::warn!("Failed to parse initializationOptions: {e}"),
            }
        }
        self.root = params.root_uri.as_ref().and_then(uri_to_path);
        self.project = self.load_project();
        if let Some(project) = &self.project {
            self.stub_generation = self.spawn_stub_generation(project);
        }

        self.apply_config();
        self.watch_files = supports_watching(&params.capabilities);
        self.pull_settings = supports_settings_pull(&params.capabilities);

        let mut capabilities = capabilities();
        capabilities.diagnostic_provider = self.pull.as_ref().map(|_| pull_diags::provider());
        InitializeResult {
            capabilities,
            server_info: Some(ServerInfo {
                name: "tix".into(),
                version: Some(crate::VERSION.into()),
            }),
        }
    }

    fn initialized(&mut self) {
        if self.watch_files {
            self.register_watchers();
        }
        if self.pull_settings {
            self.request_settings();
        }

        let registry = crate::db::Config::get(&self.db).registry(&self.db);
        let on_off = |b: bool| if b { "on" } else { "off" };
        let message = format!(
            "tix lsp ready — {} type aliases, {} global vals, diagnostics {}, inlay hints {}",
            registry.alias_count(),
            registry.global_vals().len(),
            on_off(self.editor.diagnostics.enable),
            on_off(self.editor.inlay_hints.enable),
        );
        log::info!("{message}");
        self.notify::<LogMessage>(LogMessageParams {
            typ: MessageType::INFO,
            message,
        });
    }

    fn main_loop(&mut self, connection: &Connection) -> Result<(), ProtocolError> {
        let task_rx = self.task_rx.clone();
        loop {
            let diagnostics_due = match self.diagnostics_due {
                Some(deadline) => crossbeam_channel::at(deadline),
                None => crossbeam_channel::never(),
            };

            select! {
                recv(diagnostics_due) -> _ => self.schedule_diagnostics(),
                recv(connection.receiver) -> msg => {
                    let Ok(msg) = msg else {
                        return Ok(());
                    };
                    match msg {
                        Message::Request(req) => {
                            if connection.handle_shutdown(&req)? {
                                return Ok(());
                            }
                            self.on_request(req);
                        }
                        Message::Notification(not) => {
                            if not.method == lsp_types::notification::Exit::METHOD {
                                return Ok(());
                            }
                            self.on_notification(not);
                        }
                        Message::Response(resp) => self.on_response(resp),
                    }
                }
                recv(task_rx) -> task => {
                    self.on_task(task.expect("server holds a task sender"));
                }
            }
        }
    }

    // -------------------------------------------------------------------------
    // Configuration
    // -------------------------------------------------------------------------

    /// Find and load tix.toml from the workspace root upwards.
    fn load_project(&self) -> Option<Project> {
        let root = self.root.as_ref()?;
        let Some(path) = tix_project::config::find_config(root) else {
            log::info!("No tix.toml found");
            return None;
        };
        let dir = path.parent().unwrap_or(Path::new(".")).to_path_buf();

        let config = match tix_project::config::load_config(&path) {
            Ok(config) => config,
            Err(e) => {
                log::warn!("Failed to load {}: {e}", path.display());
                return None;
            }
        };

        log::info!("Loaded project config from {}", path.display());
        if !config.stubs.paths().is_empty() {
            log::info!("Project stubs: {}", config.stubs.paths().join(", "));
        }
        if !config.context.is_empty() {
            let names: Vec<_> = config.context.keys().cloned().collect();
            log::info!("Project contexts: {}", names.join(", "));
        }
        Some(Project { config, dir })
    }

    /// `[stubs.generate]`: build stubs via nix in the background; the result
    /// comes back as `Task::StubsGenerated`.
    fn spawn_stub_generation(&self, project: &Project) -> StubGeneration {
        let Some(gen_config) = project.config.stubs.generate() else {
            return StubGeneration::Settled;
        };
        if std::env::var("TIX_BUILTIN_STUBS").is_ok() {
            log::info!(
                "[stubs.generate] configured but TIX_BUILTIN_STUBS is set, skipping runtime generation"
            );
            return StubGeneration::Settled;
        }

        log::info!("[stubs.generate] configured, spawning background stub generation");
        let gen_config = gen_config.clone();
        let dir = project.dir.clone();
        let tasks = self.tasks.clone();
        std::thread::spawn(move || {
            log::info!("Starting runtime stub generation...");
            let result = tix_project::store_stubs::generate_stubs(&gen_config, &dir)
                .map_err(|e| e.to_string());
            let _ = tasks.send(Task::StubsGenerated(result));
        });
        StubGeneration::Pending
    }

    /// Registry from the base plus generated, editor and project stubs.
    fn build_registry(&self) -> TypeAliasRegistry {
        let mut registry = self.base_registry.clone();

        if let Some(generated) = &self.generated {
            registry.set_builtin_stubs_dir(generated.stubs_dir.clone());
            for (id, root) in &generated.source_roots {
                registry.set_source_root(id.as_str(), root.clone());
            }
        }

        for path in &self.editor.stubs {
            if let Err(e) = tix_project::load_stubs(&mut registry, path) {
                log::warn!("Failed to load config stubs from {}: {e}", path.display());
            }
        }

        if let Some(project) = &self.project {
            for stub in project.config.stubs.paths() {
                let path = project.dir.join(stub);
                if let Err(e) = tix_project::load_stubs(&mut registry, &path) {
                    log::warn!("Failed to load config stub '{}': {e}", path.display());
                }
            }
        }

        if let Err(cycles) = registry.validate() {
            log::warn!("Cyclic type aliases detected: {cycles:?}");
        }
        registry
    }

    /// Push registry, contexts and diagnostics settings into the database.
    fn apply_config(&mut self) {
        let registry = self.build_registry();
        let project = self.project.as_ref().map(|p| (&p.config, p.dir.as_path()));
        self.db.set_config(registry, project, self.stub_generation);
        self.db.set_diagnostics_config(self.diagnostics_config());
        self.inputs_changed(Scope::Workspace);
    }

    /// The editor's diagnostics settings, overridden by tix.toml's
    /// `[diagnostics]`; suppressions and exclusions from both apply, with
    /// globs anchored at the workspace root and tix.toml directory.
    fn diagnostics_config(&self) -> DiagnosticsConfig {
        let mut config = self.editor.diagnostics.clone();
        config.excluded_files = rooted_all(self.root.as_deref(), &config.excluded_files);

        let Some(project) = &self.project else {
            return config;
        };
        let Some(section) = &project.config.diagnostics else {
            return config;
        };

        if let Some(level) = section.unknown_type {
            config.unknown_type = level;
        }
        config.suppress.extend(section.suppress.iter().cloned());
        config
            .excluded_files
            .extend(rooted_all(Some(&project.dir), &section.excluded_files));
        config
    }

    /// Ask the client to watch the files the server depends on.
    fn register_watchers(&mut self) {
        let watchers = WATCHED_GLOBS
            .iter()
            .map(|glob| FileSystemWatcher {
                glob_pattern: GlobPattern::String((*glob).into()),
                kind: None,
            })
            .collect();
        let options = DidChangeWatchedFilesRegistrationOptions { watchers };
        let params = RegistrationParams {
            registrations: vec![Registration {
                id: WATCHERS_REGISTRATION_ID.into(),
                method: DidChangeWatchedFiles::METHOD.into(),
                register_options: Some(
                    serde_json::to_value(options).expect("watcher options serialize"),
                ),
            }],
        };
        self.send_request::<req::RegisterCapability>(params);
    }

    // -------------------------------------------------------------------------
    // Notifications: input changes, applied on the main thread
    // -------------------------------------------------------------------------

    fn on_notification(&mut self, not: Notification) {
        match not.method.as_str() {
            DidOpenTextDocument::METHOD => self.with_params(not, Self::did_open),
            DidChangeTextDocument::METHOD => self.with_params(not, Self::did_change),
            DidCloseTextDocument::METHOD => self.with_params(not, Self::did_close),
            DidSaveTextDocument::METHOD => self.with_params(not, Self::did_save),
            DidChangeConfiguration::METHOD => self.with_params(not, Self::did_change_configuration),
            DidChangeWatchedFiles::METHOD => self.with_params(not, Self::did_change_watched_files),
            Cancel::METHOD => self.with_params(not, Self::cancel),
            method => log::debug!("ignoring notification {method}"),
        }
    }

    fn with_params<P: DeserializeOwned>(&mut self, not: Notification, f: fn(&mut Self, P)) {
        match serde_json::from_value(not.params) {
            Ok(params) => f(self, params),
            Err(e) => log::warn!("invalid {} params: {e}", not.method),
        }
    }

    fn did_open(&mut self, params: DidOpenTextDocumentParams) {
        let doc = params.text_document;
        let Some(path) = uri_to_path(&doc.uri) else {
            return;
        };
        self.db.open(&path, doc.text.into());
        self.open.insert(
            path,
            OpenFile {
                uri: doc.uri,
                version: doc.version,
                changed: self.generation,
            },
        );
        self.inputs_changed(Scope::Document);
    }

    fn did_change(&mut self, params: DidChangeTextDocumentParams) {
        let doc = params.text_document;
        let Some(path) = uri_to_path(&doc.uri) else {
            return;
        };
        // FULL sync: the last change holds the whole text.
        let Some(change) = params.content_changes.into_iter().last() else {
            return;
        };
        self.db.change(&path, change.text.into());
        if let Some(open) = self.open.get_mut(&path) {
            open.version = doc.version;
            open.changed = self.generation;
        }
        self.inputs_changed(Scope::Document);
    }

    fn did_close(&mut self, params: DidCloseTextDocumentParams) {
        let uri = params.text_document.uri;
        if let Some(path) = uri_to_path(&uri) {
            self.db.close(&path);
            self.open.remove(&path);
            self.published.remove(&path);
            self.inputs_changed(Scope::Workspace);
        }

        // Pull clients drop a closed document's diagnostics themselves.
        if self.pull.is_some() {
            return;
        }
        self.notify::<PublishDiagnostics>(PublishDiagnosticsParams {
            uri,
            diagnostics: Vec::new(),
            version: None,
        });
    }

    /// Buffers are the source of truth for .nix files; a saved tix.toml or
    /// stub file reloads the config (for clients without file watching).
    fn did_save(&mut self, params: DidSaveTextDocumentParams) {
        let Some(path) = uri_to_path(&params.text_document.uri) else {
            return;
        };
        if is_config_file(&path) {
            self.reload_project();
        }
    }

    /// A client that answers `workspace/configuration` may send anything
    /// here (Nix IDE: its whole `nix` section): pull the `tix` section again.
    fn did_change_configuration(&mut self, params: DidChangeConfigurationParams) {
        if self.pull_settings {
            self.request_settings();
            return;
        }
        match serde_json::from_value::<TixConfig>(params.settings) {
            Ok(config) => self.set_editor_config(config),
            Err(e) => log::warn!("Failed to parse configuration: {e}"),
        }
    }

    fn request_settings(&mut self) {
        let params = ConfigurationParams {
            items: vec![ConfigurationItem {
                scope_uri: None,
                section: Some(SETTINGS_SECTION.into()),
            }],
        };
        self.settings_request = Some(self.send_request::<req::WorkspaceConfiguration>(params));
    }

    /// Answers to our requests. Only the settings pull's matters; an
    /// older pull's answer is superseded by the newest.
    fn on_response(&mut self, resp: Response) {
        if self.settings_request.as_ref() != Some(&resp.id) {
            return;
        }
        self.settings_request = None;

        let result = match resp.response_result {
            Ok(result) => result,
            Err(e) => {
                log::warn!("workspace/configuration failed: {}", e.message);
                return;
            }
        };
        let settings = match serde_json::from_value::<Vec<serde_json::Value>>(result) {
            Ok(mut items) if !items.is_empty() => items.swap_remove(0),
            Ok(_) => return,
            Err(e) => {
                log::warn!("invalid workspace/configuration answer: {e}");
                return;
            }
        };
        // No `tix` section: keep the initializationOptions.
        if settings.is_null() {
            return;
        }
        match serde_json::from_value::<TixConfig>(settings) {
            Ok(config) => self.set_editor_config(config),
            Err(e) => log::warn!("Failed to parse {SETTINGS_SECTION} settings: {e}"),
        }
    }

    fn set_editor_config(&mut self, config: TixConfig) {
        let stubs_changed = config.stubs != self.editor.stubs;
        self.editor = config;

        if stubs_changed {
            self.apply_config();
            return;
        }
        self.db.set_diagnostics_config(self.diagnostics_config());
        self.inputs_changed(Scope::Workspace);
    }

    fn did_change_watched_files(&mut self, params: DidChangeWatchedFilesParams) {
        let mut reload = false;
        let mut rescan = false;
        for change in params.changes {
            let Some(path) = uri_to_path(&change.uri) else {
                continue;
            };
            if is_config_file(&path) {
                reload = true;
                continue;
            }
            // A directory came or went (or a deleted path we can't tell
            // apart): re-glob the project rather than guess its files.
            if is_directory_event(&path) {
                rescan = true;
                continue;
            }
            if change.typ != FileChangeType::CHANGED {
                self.db.project_path_changed(&path);
            }
            // Created, changed or deleted: re-read the disk (a deleted file
            // becomes missing). Open files keep their buffer.
            self.db.file_changed_on_disk(&path);
        }

        if reload {
            // Re-globs the project too.
            self.reload_project();
        } else if rescan {
            self.db.rescan_project();
        }
        self.inputs_changed(Scope::Workspace);
    }

    /// tix.toml or a stub file changed: reload the project and registry.
    fn reload_project(&mut self) {
        self.project = self.load_project();
        self.apply_config();
    }

    fn inputs_changed(&mut self, scope: Scope) {
        if let Some(pull) = &mut self.pull {
            pull.note_change(scope, self.open.len());
        }
        self.generation += 1;
        self.diagnostics_due = Some(Instant::now() + DIAGNOSTICS_DEBOUNCE);
    }

    /// `$/cancelRequest`: answer RequestCancelled now; a job that hasn't
    /// started is skipped, a running one's result is dropped.
    fn cancel(&mut self, params: CancelParams) {
        let id: RequestId = match params.id {
            NumberOrString::Number(n) => n.into(),
            NumberOrString::String(s) => s.into(),
        };
        let Some(cancelled) = self.requests.remove(&id) else {
            return;
        };
        cancelled.store(true, Ordering::Relaxed);
        self.respond(Response::new_err(
            id,
            ErrorCode::RequestCanceled as i32,
            "request cancelled".into(),
        ));
    }

    // -------------------------------------------------------------------------
    // Requests: dispatched to the worker pool
    // -------------------------------------------------------------------------

    fn on_request(&mut self, req: Request) {
        use Lane::{Latency, Normal};
        use Retry::{No, Yes};

        match req.method.as_str() {
            req::HoverRequest::METHOD => {
                self.spawn::<req::HoverRequest>(req, Latency, Yes, handlers::hover)
            }
            req::Completion::METHOD => {
                self.spawn::<req::Completion>(req, Latency, Yes, handlers::completion)
            }
            req::ResolveCompletionItem::METHOD => self.spawn::<req::ResolveCompletionItem>(
                req,
                Latency,
                No,
                handlers::completion_resolve,
            ),
            req::SignatureHelpRequest::METHOD => {
                self.spawn::<req::SignatureHelpRequest>(req, Latency, Yes, handlers::signature_help)
            }
            req::DocumentHighlightRequest::METHOD => self.spawn::<req::DocumentHighlightRequest>(
                req,
                Latency,
                Yes,
                handlers::document_highlight,
            ),
            req::SemanticTokensFullRequest::METHOD => self.spawn::<req::SemanticTokensFullRequest>(
                req,
                Normal,
                Yes,
                handlers::semantic_tokens,
            ),
            req::InlayHintRequest::METHOD => {
                self.spawn::<req::InlayHintRequest>(req, Normal, Yes, handlers::inlay_hint)
            }
            req::GotoDefinition::METHOD => {
                self.spawn::<req::GotoDefinition>(req, Normal, No, handlers::goto_definition)
            }
            req::GotoTypeDefinition::METHOD => self.spawn::<req::GotoTypeDefinition>(
                req,
                Normal,
                No,
                handlers::goto_type_definition,
            ),
            req::DocumentSymbolRequest::METHOD => {
                self.spawn::<req::DocumentSymbolRequest>(req, Normal, No, handlers::document_symbol)
            }
            req::DocumentLinkRequest::METHOD => {
                self.spawn::<req::DocumentLinkRequest>(req, Normal, No, handlers::document_link)
            }
            req::Formatting::METHOD => {
                self.spawn::<req::Formatting>(req, Normal, No, handlers::formatting)
            }
            req::FoldingRangeRequest::METHOD => {
                self.spawn::<req::FoldingRangeRequest>(req, Normal, No, handlers::folding_range)
            }
            req::SelectionRangeRequest::METHOD => {
                self.spawn::<req::SelectionRangeRequest>(req, Normal, No, handlers::selection_range)
            }
            req::References::METHOD => {
                self.spawn::<req::References>(req, Normal, No, handlers::references)
            }
            req::PrepareRenameRequest::METHOD => {
                self.spawn::<req::PrepareRenameRequest>(req, Normal, No, handlers::prepare_rename)
            }
            req::Rename::METHOD => self.spawn::<req::Rename>(req, Normal, No, handlers::rename),
            req::CodeActionRequest::METHOD => {
                self.spawn::<req::CodeActionRequest>(req, Normal, No, handlers::code_action)
            }
            req::WorkspaceSymbolRequest::METHOD => self.spawn::<req::WorkspaceSymbolRequest>(
                req,
                Normal,
                No,
                handlers::workspace_symbol,
            ),
            req::DocumentDiagnosticRequest::METHOD => self.spawn::<req::DocumentDiagnosticRequest>(
                req,
                Normal,
                Yes,
                // All work is queries, so it runs in phase 1; phase 2 just hands it back.
                |db, ctx, params| {
                    let report = pull_diags::document_diagnostic(db, ctx, params);
                    Box::new(move || report)
                },
            ),
            EmbeddedRegions::METHOD => {
                self.spawn::<EmbeddedRegions>(req, Normal, Yes, handlers::embedded_regions)
            }
            req::ExecuteCommand::METHOD => self.execute_command(req),
            method => {
                let message = format!("unhandled method {method}");
                self.respond(Response::new_err(
                    req.id,
                    ErrorCode::MethodNotFound as i32,
                    message,
                ));
            }
        }
    }

    /// Run `handler` on a worker against a database snapshot.
    fn spawn<R>(
        &mut self,
        req: Request,
        lane: Lane,
        retry: Retry,
        handler: fn(&TixDatabase, &Ctx, R::Params) -> handlers::Deferred<R::Result>,
    ) where
        R: LspRequest,
        R::Params: Send + 'static,
        R::Result: 'static,
    {
        let params: R::Params = match serde_json::from_value(req.params.clone()) {
            Ok(params) => params,
            Err(e) => {
                let message = format!("invalid params for {}: {e}", req.method);
                self.respond(Response::new_err(
                    req.id,
                    ErrorCode::InvalidParams as i32,
                    message,
                ));
                return;
            }
        };

        let cancelled = Arc::clone(
            self.requests
                .entry(req.id.clone())
                .or_insert_with(|| Arc::new(AtomicBool::new(false))),
        );
        let ctx = self.ctx();
        let db = self.db.clone();
        let tasks = self.tasks.clone();

        self.pool.spawn(lane, move || {
            if cancelled.load(Ordering::Relaxed) {
                return;
            }

            let deferred = guarded(|| handler(&db, &ctx, params));
            // Drop the snapshot before the feature code: a pending write
            // waits on it.
            drop(db);
            let outcome = deferred.and_then(guarded);

            let id = req.id.clone();
            let task = match outcome {
                Ok(result) => Task::Respond(Response::new_ok(id, result)),
                Err(Failure::Cancelled) if retry == Retry::Yes => Task::Retry(req),
                Err(Failure::Cancelled) => Task::Respond(Response::new_err(
                    id,
                    ErrorCode::ContentModified as i32,
                    "content modified".into(),
                )),
                Err(Failure::Panicked(message)) => {
                    log::error!("{} handler panicked: {message}", req.method);
                    Task::Respond(Response::new_err(
                        id,
                        ErrorCode::InternalError as i32,
                        format!("{} failed: {message}", req.method),
                    ))
                }
            };
            let _ = tasks.send(task);
        });
    }

    fn ctx(&self) -> Ctx {
        Ctx {
            inlay_hints: self.editor.inlay_hints.enable,
            embedded_highlight: self.editor.embedded_highlight,
            background: self.pool.background(),
        }
    }

    fn execute_command(&mut self, req: Request) {
        let params: ExecuteCommandParams = match serde_json::from_value(req.params.clone()) {
            Ok(params) => params,
            Err(e) => {
                let message = format!("invalid executeCommand params: {e}");
                self.respond(Response::new_err(
                    req.id,
                    ErrorCode::InvalidParams as i32,
                    message,
                ));
                return;
            }
        };

        let result = match params.command.as_str() {
            DEBUG_STATS_COMMAND => {
                serde_json::json!({ "checked_files": self.db.live_check_files() })
            }
            DEBUG_MEMORY_COMMAND => serde_json::Value::String(self.memory_report()),
            #[cfg(feature = "test_support")]
            DEBUG_PANIC_COMMAND => {
                self.spawn::<req::ExecuteCommand>(
                    req,
                    Lane::Normal,
                    Retry::No,
                    handlers::debug_panic,
                );
                return;
            }
            #[cfg(feature = "test_support")]
            DEBUG_HOLD_COMMAND => {
                self.spawn::<req::ExecuteCommand>(
                    req,
                    Lane::Normal,
                    Retry::No,
                    handlers::debug_hold,
                );
                return;
            }
            command => {
                let message = format!("unknown command {command}");
                self.respond(Response::new_err(
                    req.id,
                    ErrorCode::InvalidParams as i32,
                    message,
                ));
                return;
            }
        };
        self.respond(Response::new_ok(req.id, result));
    }

    /// Human-readable memo statistics and RSS. Collecting the stats is a
    /// write: it cancels running queries, diagnostics included, so they are
    /// rescheduled as after an edit.
    fn memory_report(&mut self) -> String {
        const BYTES_PER_KIB: usize = 1024;

        let mut report = format!(
            "RSS: {:.1} MiB\nfiles known: {}\nopen files: {}\nlive full checks: {}\n\n",
            lang_check::rss_mb(),
            self.db.file_count(),
            self.open.len(),
            self.db.live_check_files().len(),
        );
        report.push_str("query                          memos   fields KiB  metadata KiB\n");
        for q in self.db.query_stats() {
            report.push_str(&format!(
                "{:<30} {:>6} {:>12} {:>13}\n",
                q.name,
                q.count,
                q.size_of_fields / BYTES_PER_KIB,
                q.size_of_metadata / BYTES_PER_KIB,
            ));
        }

        self.inputs_changed(Scope::Workspace);
        report
    }

    // -------------------------------------------------------------------------
    // Tasks from workers
    // -------------------------------------------------------------------------

    fn on_task(&mut self, task: Task) {
        match task {
            // Dropped if the client cancelled the request meanwhile.
            Task::Respond(resp) => {
                if self.requests.remove(&resp.id).is_some() {
                    self.respond(resp);
                }
            }
            Task::Retry(req) => {
                // Skip if cancelled by the client meanwhile.
                if self.requests.remove(&req.id).is_some() {
                    self.on_request(req);
                }
            }
            Task::Diagnostics(diags) => self.on_diagnostics(diags),
            Task::StubsGenerated(result) => self.stubs_generated(result),
        }
    }

    /// Reload contexts either way: ones still missing now warn.
    fn stubs_generated(&mut self, result: Result<GeneratedStubs, String>) {
        match result {
            Ok(generated) => {
                log::info!("Generated stubs: {}", generated.stubs_dir.display());
                self.generated = Some(generated);
            }
            Err(e) => log::warn!("Stub generation failed: {e}"),
        }
        self.stub_generation = StubGeneration::Settled;
        self.apply_config();
    }

    fn respond(&self, resp: Response) {
        let _ = self.client.send(resp.into());
    }

    // -------------------------------------------------------------------------
    // Diagnostics
    // -------------------------------------------------------------------------

    /// Pull mode: send a pending refresh. Push mode: one job computes every
    /// open file's diagnostics on a fresh snapshot.
    /// Files are checked one at a time to bound memory.
    fn schedule_diagnostics(&mut self) {
        self.diagnostics_due = None;
        if let Some(pull) = &mut self.pull {
            if pull.take_refresh() {
                self.send_request::<req::WorkspaceDiagnosticRefresh>(());
            }
            return;
        }

        let generation = self.generation;
        let files = by_recency(&self.open);
        if files.is_empty() {
            return;
        }

        let db = self.db.clone();
        let tasks = self.tasks.clone();
        self.pool.spawn(Lane::Normal, move || {
            for (path, version) in files {
                let diagnostics = match guarded(|| db.file_diagnostics(&path)) {
                    Ok(diagnostics) => diagnostics,
                    // A newer change schedules a new job.
                    Err(Failure::Cancelled) => return,
                    Err(Failure::Panicked(message)) => {
                        log::error!("diagnostics for {} panicked: {message}", path.display());
                        continue;
                    }
                };
                let _ = tasks.send(Task::Diagnostics(FileDiagnostics {
                    generation,
                    path,
                    version,
                    diagnostics,
                }));
            }
        });
    }

    /// Publish diagnostics that are current and differ from the last ones
    /// sent for that file and version.
    fn on_diagnostics(&mut self, diags: FileDiagnostics) {
        if diags.generation != self.generation {
            return;
        }
        let Some(open) = self.open.get(&diags.path) else {
            return;
        };
        if open.version != diags.version {
            return;
        }

        let unchanged = self
            .published
            .get(&diags.path)
            .is_some_and(|(version, last)| {
                *version == diags.version && **last == *diags.diagnostics
            });
        if unchanged {
            return;
        }

        let params = PublishDiagnosticsParams {
            uri: open.uri.clone(),
            diagnostics: (*diags.diagnostics).clone(),
            version: Some(diags.version),
        };
        self.published
            .insert(diags.path, (diags.version, diags.diagnostics));
        self.notify::<PublishDiagnostics>(params);
    }

    // -------------------------------------------------------------------------
    // Outgoing messages
    // -------------------------------------------------------------------------

    fn notify<N: LspNotification>(&self, params: N::Params) {
        let not = Notification::new(N::METHOD.into(), params);
        let _ = self.client.send(not.into());
    }

    fn send_request<R: LspRequest>(&mut self, params: R::Params) -> RequestId {
        self.next_request_id += 1;
        let id = RequestId::from(format!("tix-{}", self.next_request_id));
        let req = Request::new(id.clone(), R::METHOD.into(), params);
        let _ = self.client.send(req.into());
        id
    }
}

/// Whether the client can register file watchers at runtime.
fn rooted_all(base: Option<&Path>, patterns: &[String]) -> Vec<String> {
    patterns.iter().map(|p| rooted(base, p)).collect()
}

fn supports_watching(caps: &ClientCapabilities) -> bool {
    caps.workspace
        .as_ref()
        .and_then(|w| w.did_change_watched_files)
        .and_then(|w| w.dynamic_registration)
        .unwrap_or(false)
}

fn supports_settings_pull(caps: &ClientCapabilities) -> bool {
    caps.workspace
        .as_ref()
        .and_then(|w| w.configuration)
        .unwrap_or(false)
}

/// An existing directory, or a vanished path that wasn't a .nix file.
fn is_directory_event(path: &Path) -> bool {
    if path.exists() {
        return path.is_dir();
    }
    path.extension().is_none_or(|e| e != NIX_EXTENSION)
}

fn is_config_file(path: &Path) -> bool {
    path.file_name().is_some_and(|n| n == PROJECT_CONFIG_FILE)
        || path.extension().is_some_and(|e| e == STUB_EXTENSION)
}

fn capabilities() -> ServerCapabilities {
    #[allow(unused_mut)] // pushed to in test builds
    let mut commands = vec![DEBUG_STATS_COMMAND.into(), DEBUG_MEMORY_COMMAND.into()];
    #[cfg(feature = "test_support")]
    commands.push(DEBUG_PANIC_COMMAND.into());
    #[cfg(feature = "test_support")]
    commands.push(DEBUG_HOLD_COMMAND.into());

    ServerCapabilities {
        // Full document sync: the editor sends the entire file on each change.
        text_document_sync: Some(TextDocumentSyncCapability::Kind(TextDocumentSyncKind::FULL)),
        hover_provider: Some(HoverProviderCapability::Simple(true)),
        definition_provider: Some(OneOf::Left(true)),
        type_definition_provider: Some(TypeDefinitionProviderCapability::Simple(true)),
        completion_provider: Some(CompletionOptions {
            trigger_characters: Some(vec![".".to_string()]),
            resolve_provider: Some(true),
            ..Default::default()
        }),
        document_symbol_provider: Some(OneOf::Left(true)),
        document_link_provider: Some(DocumentLinkOptions {
            resolve_provider: Some(false),
            work_done_progress_options: Default::default(),
        }),
        document_formatting_provider: Some(OneOf::Left(true)),
        folding_range_provider: Some(FoldingRangeProviderCapability::Simple(true)),
        selection_range_provider: Some(SelectionRangeProviderCapability::Simple(true)),
        references_provider: Some(OneOf::Left(true)),
        document_highlight_provider: Some(OneOf::Left(true)),
        rename_provider: Some(OneOf::Right(RenameOptions {
            prepare_provider: Some(true),
            work_done_progress_options: Default::default(),
        })),
        semantic_tokens_provider: Some(SemanticTokensServerCapabilities::SemanticTokensOptions(
            SemanticTokensOptions {
                legend: crate::semantic_tokens::legend(),
                full: Some(SemanticTokensFullOptions::Bool(true)),
                range: None,
                work_done_progress_options: Default::default(),
            },
        )),
        code_action_provider: Some(CodeActionProviderCapability::Simple(true)),
        workspace_symbol_provider: Some(OneOf::Left(true)),
        inlay_hint_provider: Some(OneOf::Left(true)),
        signature_help_provider: Some(SignatureHelpOptions {
            trigger_characters: Some(vec![" ".to_string()]),
            retrigger_characters: None,
            work_done_progress_options: Default::default(),
        }),
        execute_command_provider: Some(ExecuteCommandOptions {
            commands,
            work_done_progress_options: Default::default(),
        }),
        experimental: Some(serde_json::json!({
            embedded::CAPABILITY: {
                "highlightLanguages": crate::embedded::highlight::languages(),
            },
        })),
        ..Default::default()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn diagnostics_order_by_recency() {
        let file = |name: &str, changed| {
            let path = PathBuf::from(format!("/p/{name}"));
            let uri = Url::from_file_path(&path).unwrap();
            let open = OpenFile {
                uri,
                version: 0,
                changed,
            };
            (path, open)
        };
        let open: HashMap<_, _> = [file("a.nix", 3), file("b.nix", 7), file("c.nix", 5)]
            .into_iter()
            .collect();

        let order: Vec<_> = by_recency(&open).into_iter().map(|(p, _)| p).collect();

        let expected: Vec<_> = ["b.nix", "c.nix", "a.nix"]
            .iter()
            .map(|n| PathBuf::from(format!("/p/{n}")))
            .collect();
        assert_eq!(order, expected);
    }

    /// `@demo` from `[stubs.generate.systems.demo]` resolves once
    /// generation reports a stubs dir holding `demo.tix`.
    #[test]
    fn generated_context_resolves_after_generation() {
        let project = crate::test_util::TempProject::new(&[
            (
                "tix.toml",
                indoc::indoc! {r#"
                    [stubs.generate.systems.demo]
                    options_expr = "{}"

                    [context.demo]
                    includes = ["mod.nix"]
                    stubs = ["@demo"]
                "#},
            ),
            ("stubs/demo.tix", "val config :: { name: string };"),
        ]);

        let (client, _) = unbounded();
        let mut server = Server::new(client, TypeAliasRegistry::with_builtins(), None);
        let config = tix_project::config::load_config(&project.path("tix.toml")).unwrap();
        server.project = Some(Project {
            config,
            dir: project.root_dir(),
        });
        server.stub_generation = StubGeneration::Pending;
        server.apply_config();

        let demo_args = |server: &Server| {
            let contexts = crate::db::Config::get(&server.db).contexts(&server.db);
            contexts.contexts[0].args.clone()
        };
        assert!(demo_args(&server).is_empty());

        server.on_task(Task::StubsGenerated(Ok(GeneratedStubs {
            stubs_dir: project.path("stubs"),
            source_roots: Vec::new(),
        })));

        assert_eq!(server.stub_generation, StubGeneration::Settled);
        assert!(demo_args(&server).contains_key("config"));
    }
}
