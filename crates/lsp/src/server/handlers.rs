// ==============================================================================
// Request handlers: run on worker threads against a database snapshot
// ==============================================================================
//
// Each handler builds the `FileSnapshot`s it needs from db queries, then
// calls the feature module. A write on the main thread cancels the queries
// (salsa unwinds with `Cancelled`); the scheduler retries or answers
// ContentModified.

use std::path::PathBuf;

use crossbeam_channel::Sender;
use lsp_server::{Message, Notification};
use lsp_types::notification::{Notification as _, ShowMessage};
use lsp_types::*;
use rowan::ast::AstNode;

use crate::db::{Config, TixDatabase};
use crate::snapshot::{file_snapshot, syntax_snapshots, DbSources, Need};
use crate::state::FileSnapshot;

/// Server state a handler may read, copied from the main loop at dispatch.
pub struct Ctx {
    /// Canonical paths of the open files.
    pub open: Vec<PathBuf>,
    pub inlay_hints: bool,
    /// For notifications to the client (e.g. `window/showMessage`).
    pub client: Sender<Message>,
}

/// Canonical path of a `file://` URI. Falls back to the raw path for files
/// that don't exist on disk (yet).
pub fn uri_to_path(uri: &Url) -> Option<PathBuf> {
    if uri.scheme() != "file" {
        return None;
    }
    uri.to_file_path()
        .ok()
        .map(|p| p.canonicalize().unwrap_or(p))
}

fn snapshot(db: &TixDatabase, uri: &Url, need: Need) -> Option<(FileSnapshot, rnix::Root)> {
    let path = uri_to_path(uri)?;
    let snap = file_snapshot(db, &path, need);
    let root = snap.syntax.parsed.tree();
    Some((snap, root))
}

pub fn hover(db: &TixDatabase, _: &Ctx, params: HoverParams) -> Option<Hover> {
    let pos = params.text_document_position_params;
    let (snap, root) = snapshot(db, &pos.text_document.uri, Need::Inference)?;
    let registry = Config::get(db).registry(db);
    crate::hover::hover(&snap, pos.position, &root, &registry.docs)
}

pub fn signature_help(
    db: &TixDatabase,
    _: &Ctx,
    params: SignatureHelpParams,
) -> Option<SignatureHelp> {
    let pos = params.text_document_position_params;
    let (snap, root) = snapshot(db, &pos.text_document.uri, Need::Inference)?;
    crate::signature_help::signature_help(&snap, pos.position, &root)
}

pub fn goto_definition(
    db: &TixDatabase,
    _: &Ctx,
    params: GotoDefinitionParams,
) -> Option<GotoDefinitionResponse> {
    let pos = params.text_document_position_params;
    let uri = &pos.text_document.uri;
    let (snap, root) = snapshot(db, uri, Need::Syntax)?;
    let registry = Config::get(db).registry(db);
    crate::goto_def::goto_definition(&DbSources(db), &registry, &snap, pos.position, uri, &root)
        .map(GotoDefinitionResponse::Scalar)
}

pub fn goto_type_definition(
    db: &TixDatabase,
    _: &Ctx,
    params: GotoDefinitionParams,
) -> Option<GotoDefinitionResponse> {
    let pos = params.text_document_position_params;
    let (snap, root) = snapshot(db, &pos.text_document.uri, Need::Inference)?;
    let registry = Config::get(db).registry(db);
    let locations = crate::type_def::goto_type_definition(&snap, pos.position, &root, &registry);
    if locations.is_empty() {
        return None;
    }
    Some(GotoDefinitionResponse::Array(locations))
}

pub fn completion(
    db: &TixDatabase,
    _: &Ctx,
    params: CompletionParams,
) -> Option<CompletionResponse> {
    let pos = params.text_document_position;
    let path = uri_to_path(&pos.text_document.uri)?;
    let snap = file_snapshot(db, &path, Need::Inference);
    let root = snap.syntax.parsed.tree();
    let registry = Config::get(db).registry(db);
    crate::completion::completion(
        &snap,
        pos.position,
        &root,
        &registry.docs,
        &snap.syntax.line_index,
        Some(&path),
    )
}

/// Fills in documentation from the registry's doc index, using the alias
/// name and field path that completion stored in the item's `data`.
pub fn completion_resolve(db: &TixDatabase, _: &Ctx, mut item: CompletionItem) -> CompletionItem {
    if item.documentation.is_some() {
        return item;
    }
    let Some(data) = &item.data else {
        return item;
    };
    let alias = data.get("alias").and_then(|v| v.as_str());
    let path = data.get("path").and_then(|v| v.as_array());
    let (Some(alias), Some(path)) = (alias, path) else {
        return item;
    };

    let path: Vec<smol_str::SmolStr> = path
        .iter()
        .filter_map(|v| v.as_str().map(smol_str::SmolStr::from))
        .collect();
    let registry = Config::get(db).registry(db);
    if let Some(doc) = registry.docs.field_doc(alias, &path) {
        item.documentation = Some(Documentation::MarkupContent(MarkupContent {
            kind: MarkupKind::Markdown,
            value: doc.to_string(),
        }));
    }
    item
}

pub fn document_symbol(
    db: &TixDatabase,
    _: &Ctx,
    params: DocumentSymbolParams,
) -> Option<DocumentSymbolResponse> {
    let (snap, root) = snapshot(db, &params.text_document.uri, Need::Syntax)?;
    let symbols = crate::document_symbol::document_symbols(&snap, &root);
    Some(DocumentSymbolResponse::Nested(symbols))
}

pub fn document_link(
    db: &TixDatabase,
    _: &Ctx,
    params: DocumentLinkParams,
) -> Option<Vec<DocumentLink>> {
    let (snap, root) = snapshot(db, &params.text_document.uri, Need::Syntax)?;
    Some(crate::document_link::document_links(&snap, &root))
}

pub fn formatting(
    db: &TixDatabase,
    _: &Ctx,
    params: DocumentFormattingParams,
) -> Option<Vec<TextEdit>> {
    let (snap, root) = snapshot(db, &params.text_document.uri, Need::Syntax)?;
    let contents = root.syntax().text().to_string();
    crate::formatting::format_document(&contents, &snap.syntax.line_index)
}

pub fn selection_range(
    db: &TixDatabase,
    _: &Ctx,
    params: SelectionRangeParams,
) -> Option<Vec<SelectionRange>> {
    let (snap, root) = snapshot(db, &params.text_document.uri, Need::Syntax)?;
    Some(crate::selection_range::selection_ranges(
        &snap,
        params.positions,
        &root,
    ))
}

pub fn references(db: &TixDatabase, ctx: &Ctx, params: ReferenceParams) -> Option<Vec<Location>> {
    let pos = params.text_document_position;
    let uri = &pos.text_document.uri;
    let (snap, root) = snapshot(db, uri, Need::Syntax)?;
    let open = syntax_snapshots(db, &ctx.open);
    Some(crate::references::find_references_cross_file(
        &DbSources(db),
        &open,
        &snap,
        pos.position,
        uri,
        &root,
        params.context.include_declaration,
    ))
}

pub fn document_highlight(
    db: &TixDatabase,
    _: &Ctx,
    params: DocumentHighlightParams,
) -> Option<Vec<DocumentHighlight>> {
    let pos = params.text_document_position_params;
    let (snap, root) = snapshot(db, &pos.text_document.uri, Need::Syntax)?;
    Some(crate::document_highlight::document_highlight(
        &snap,
        pos.position,
        &root,
    ))
}

pub fn prepare_rename(
    db: &TixDatabase,
    _: &Ctx,
    params: TextDocumentPositionParams,
) -> Option<PrepareRenameResponse> {
    let (snap, root) = snapshot(db, &params.text_document.uri, Need::Syntax)?;
    crate::rename::prepare_rename(&snap, params.position, &root)
}

pub fn rename(db: &TixDatabase, ctx: &Ctx, params: RenameParams) -> Option<WorkspaceEdit> {
    let pos = params.text_document_position;
    let uri = &pos.text_document.uri;
    let path = uri_to_path(uri)?;
    let snap = file_snapshot(db, &path, Need::Syntax);
    let root = snap.syntax.parsed.tree();
    let open = syntax_snapshots(db, &ctx.open);

    let result = crate::rename::rename(
        &snap,
        pos.position,
        &params.new_name,
        uri,
        &root,
        Some(&open),
        Some(&path),
    )?;

    // Cross-file rename can be partial; say so in the editor.
    if let Some(message) = result.warning {
        let params = ShowMessageParams {
            typ: MessageType::WARNING,
            message,
        };
        let _ = ctx
            .client
            .send(Notification::new(ShowMessage::METHOD.into(), params).into());
    }
    Some(result.edit)
}

pub fn semantic_tokens(
    db: &TixDatabase,
    _: &Ctx,
    params: SemanticTokensParams,
) -> Option<SemanticTokensResult> {
    let (snap, root) = snapshot(db, &params.text_document.uri, Need::Syntax)?;
    let data = crate::semantic_tokens::semantic_tokens(&snap, &root);
    Some(SemanticTokensResult::Tokens(SemanticTokens {
        result_id: None,
        data,
    }))
}

pub fn inlay_hint(db: &TixDatabase, ctx: &Ctx, params: InlayHintParams) -> Option<Vec<InlayHint>> {
    if !ctx.inlay_hints {
        return Some(Vec::new());
    }
    let (snap, root) = snapshot(db, &params.text_document.uri, Need::Inference)?;
    Some(crate::inlay_hint::inlay_hints(&snap, params.range, &root))
}

pub fn code_action(
    db: &TixDatabase,
    _: &Ctx,
    params: CodeActionParams,
) -> Option<CodeActionResponse> {
    let (snap, root) = snapshot(db, &params.text_document.uri, Need::Inference)?;
    let actions = crate::code_actions::code_actions(&snap, &params, &root);
    if actions.is_empty() {
        return None;
    }
    Some(actions)
}

pub fn workspace_symbol(
    db: &TixDatabase,
    ctx: &Ctx,
    params: WorkspaceSymbolParams,
) -> Option<WorkspaceSymbolResponse> {
    // TODO: use the project index's symbol index instead of open files only.
    let open = syntax_snapshots(db, &ctx.open);
    crate::workspace_symbols::handle_workspace_symbols(&open, &params.query)
        .map(WorkspaceSymbolResponse::Flat)
}

/// `tix.debug.panic`: a handler that always panics, for tests of the
/// server's panic isolation.
#[cfg(feature = "test_support")]
pub fn debug_panic(_: &TixDatabase, _: &Ctx, _: ExecuteCommandParams) -> Option<serde_json::Value> {
    panic!("tix.debug.panic");
}
