// ==============================================================================
// Request handlers: run on worker threads against a database snapshot
// ==============================================================================
//
// A handler runs in two phases so slow feature code never stalls an edit.
// An input write on the main thread waits until every database handle is
// dropped, and only query reads notice a pending write (salsa unwinds them
// with `Cancelled`; the scheduler retries or answers ContentModified).
//
// 1. With the database: read what the feature needs from queries. The
//    outputs are `Arc`s, so this copies nothing big.
// 2. `Deferred`: the feature code, on owned data, after the scheduler
//    dropped the handle.
//
// Cross-file handlers (goto-def, references, rename, workspace symbols)
// can't know up front which files they need. They do all their work in
// phase 1 but read other files only through queries, so a pending write
// cancels them between files.

use std::path::PathBuf;

use lsp_types::*;
use rowan::ast::AstNode;

use super::scheduler::Background;
use crate::config::EmbeddedHighlight;
use crate::db::{Config, TixDatabase};
use crate::embedded::protocol::{region_info, EmbeddedRegionsParams, RegionInfo};
use crate::snapshot::{completion_snapshot, file_snapshot, DbSources, Need};
use crate::state::FileSnapshot;

/// Feature work that runs after the handler's database handle is dropped.
/// Must not capture a database handle.
pub type Deferred<T> = Box<dyn FnOnce() -> T + Send>;

/// A result computed in phase 1.
fn ready<T: Send + 'static>(value: T) -> Deferred<T> {
    Box::new(move || value)
}

/// Server state a handler may read, copied from the main loop at dispatch.
pub struct Ctx {
    pub inlay_hints: bool,
    pub embedded_highlight: EmbeddedHighlight,
    pub background: Background,
}

#[cfg(test)]
impl Ctx {
    /// Inlay hints on; background jobs run inline.
    pub fn for_tests() -> Self {
        Ctx {
            inlay_hints: true,
            embedded_highlight: EmbeddedHighlight::default(),
            background: Background::inline(),
        }
    }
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

fn snapshot(db: &TixDatabase, uri: &Url, need: Need) -> Option<FileSnapshot> {
    let path = uri_to_path(uri)?;
    Some(file_snapshot(db, &path, need))
}

/// Phase 2 for a single-file feature: `feature(snapshot, root)` on the
/// file's syntax tree.
fn defer<T: Send + 'static>(
    snap: Option<FileSnapshot>,
    feature: impl FnOnce(&FileSnapshot, &rnix::Root) -> Option<T> + Send + 'static,
) -> Deferred<Option<T>> {
    let Some(snap) = snap else {
        return ready(None);
    };
    Box::new(move || {
        let root = snap.syntax.parsed.tree();
        feature(&snap, &root)
    })
}

pub fn hover(db: &TixDatabase, _: &Ctx, params: HoverParams) -> Deferred<Option<Hover>> {
    let pos = params.text_document_position_params;
    let snap = snapshot(db, &pos.text_document.uri, Need::Inference);
    let registry = Config::get(db).registry(db);
    defer(snap, move |snap, root| {
        crate::hover::hover(snap, pos.position, root, &registry.docs)
    })
}

pub fn signature_help(
    db: &TixDatabase,
    _: &Ctx,
    params: SignatureHelpParams,
) -> Deferred<Option<SignatureHelp>> {
    let pos = params.text_document_position_params;
    let snap = snapshot(db, &pos.text_document.uri, Need::Inference);
    defer(snap, move |snap, root| {
        crate::signature_help::signature_help(snap, pos.position, root)
    })
}

/// Cross-file: may read import targets, through queries. Needs inference:
/// config option keys resolve through the module's config type.
pub fn goto_definition(
    db: &TixDatabase,
    _: &Ctx,
    params: GotoDefinitionParams,
) -> Deferred<Option<GotoDefinitionResponse>> {
    let pos = params.text_document_position_params;
    let uri = &pos.text_document.uri;
    let Some(snap) = snapshot(db, uri, Need::Inference) else {
        return ready(None);
    };
    let root = snap.syntax.parsed.tree();
    let registry = Config::get(db).registry(db);
    let location = crate::goto_def::goto_definition(
        &DbSources(db),
        &registry,
        &snap,
        pos.position,
        uri,
        &root,
    );
    ready(location.map(GotoDefinitionResponse::Scalar))
}

pub fn goto_type_definition(
    db: &TixDatabase,
    _: &Ctx,
    params: GotoDefinitionParams,
) -> Deferred<Option<GotoDefinitionResponse>> {
    let pos = params.text_document_position_params;
    let snap = snapshot(db, &pos.text_document.uri, Need::Inference);
    let registry = Config::get(db).registry(db);
    defer(snap, move |snap, root| {
        let locations = crate::type_def::goto_type_definition(snap, pos.position, root, &registry);
        if locations.is_empty() {
            return None;
        }
        Some(GotoDefinitionResponse::Array(locations))
    })
}

/// Uses the last complete check when the newest isn't ready quickly (see
/// `completion_snapshot`), always with the newest tree.
pub fn completion(
    db: &TixDatabase,
    ctx: &Ctx,
    params: CompletionParams,
) -> Deferred<Option<CompletionResponse>> {
    let pos = params.text_document_position;
    let Some(path) = uri_to_path(&pos.text_document.uri) else {
        return ready(None);
    };
    let newest = file_snapshot(db, &path, Need::Syntax).syntax;
    let analysis = completion_snapshot(db, &path, &|job| ctx.background.spawn(job));
    let registry = Config::get(db).registry(db);

    Box::new(move || {
        let root = newest.parsed.tree();
        crate::completion::completion(
            &analysis,
            pos.position,
            &root,
            &registry.docs,
            &newest.line_index,
        )
    })
}

/// Fills in documentation from the registry's doc index, using the alias
/// name and field path that completion stored in the item's `data`.
pub fn completion_resolve(
    db: &TixDatabase,
    _: &Ctx,
    item: CompletionItem,
) -> Deferred<CompletionItem> {
    let registry = Config::get(db).registry(db);
    Box::new(move || resolve_item_docs(&registry, item))
}

fn resolve_item_docs(
    registry: &lang_check::aliases::TypeAliasRegistry,
    mut item: CompletionItem,
) -> CompletionItem {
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
) -> Deferred<Option<DocumentSymbolResponse>> {
    let snap = snapshot(db, &params.text_document.uri, Need::Syntax);
    defer(snap, |snap, root| {
        let symbols = crate::document_symbol::document_symbols(snap, root);
        Some(DocumentSymbolResponse::Nested(symbols))
    })
}

pub fn document_link(
    db: &TixDatabase,
    _: &Ctx,
    params: DocumentLinkParams,
) -> Deferred<Option<Vec<DocumentLink>>> {
    let snap = snapshot(db, &params.text_document.uri, Need::Syntax);
    defer(snap, |snap, root| {
        Some(crate::document_link::document_links(snap, root))
    })
}

pub fn formatting(
    db: &TixDatabase,
    _: &Ctx,
    params: DocumentFormattingParams,
) -> Deferred<Option<Vec<TextEdit>>> {
    let snap = snapshot(db, &params.text_document.uri, Need::Syntax);
    defer(snap, |snap, root| {
        let contents = root.syntax().text().to_string();
        crate::formatting::format_document(&contents, &snap.syntax.line_index)
    })
}

pub fn folding_range(
    db: &TixDatabase,
    _: &Ctx,
    params: FoldingRangeParams,
) -> Deferred<Option<Vec<FoldingRange>>> {
    let snap = snapshot(db, &params.text_document.uri, Need::Syntax);
    defer(snap, |snap, root| {
        Some(crate::folding_range::folding_ranges(snap, root))
    })
}

pub fn selection_range(
    db: &TixDatabase,
    _: &Ctx,
    params: SelectionRangeParams,
) -> Deferred<Option<Vec<SelectionRange>>> {
    let snap = snapshot(db, &params.text_document.uri, Need::Syntax);
    defer(snap, move |snap, root| {
        Some(crate::selection_range::selection_ranges(
            snap,
            params.positions,
            root,
        ))
    })
}

/// Cross-file: reads the importers from the project index, through queries.
pub fn references(
    db: &TixDatabase,
    _: &Ctx,
    params: ReferenceParams,
) -> Deferred<Option<Vec<Location>>> {
    let pos = params.text_document_position;
    let uri = &pos.text_document.uri;
    let Some(snap) = snapshot(db, uri, Need::Syntax) else {
        return ready(None);
    };
    let root = snap.syntax.parsed.tree();
    ready(Some(crate::references::find_references_cross_file(
        &DbSources(db),
        &snap,
        pos.position,
        uri,
        &root,
        params.context.include_declaration,
    )))
}

pub fn document_highlight(
    db: &TixDatabase,
    _: &Ctx,
    params: DocumentHighlightParams,
) -> Deferred<Option<Vec<DocumentHighlight>>> {
    let pos = params.text_document_position_params;
    let snap = snapshot(db, &pos.text_document.uri, Need::Syntax);
    defer(snap, move |snap, root| {
        Some(crate::document_highlight::document_highlight(
            snap,
            pos.position,
            root,
        ))
    })
}

pub fn prepare_rename(
    db: &TixDatabase,
    _: &Ctx,
    params: TextDocumentPositionParams,
) -> Deferred<Option<PrepareRenameResponse>> {
    let snap = snapshot(db, &params.text_document.uri, Need::Syntax);
    defer(snap, move |snap, root| {
        crate::rename::prepare_rename(snap, params.position, root)
    })
}

/// Cross-file: edits importers from the project index (open or not),
/// read through queries.
pub fn rename(db: &TixDatabase, _: &Ctx, params: RenameParams) -> Deferred<Option<WorkspaceEdit>> {
    let pos = params.text_document_position;
    let uri = &pos.text_document.uri;
    let Some(path) = uri_to_path(uri) else {
        return ready(None);
    };
    let snap = file_snapshot(db, &path, Need::Syntax);
    let root = snap.syntax.parsed.tree();
    let sources = DbSources(db);
    let cross_file = crate::rename::CrossFile {
        sources: &sources,
        path: &path,
    };
    ready(crate::rename::rename(
        &snap,
        pos.position,
        &params.new_name,
        uri,
        &root,
        Some(cross_file),
    ))
}

pub fn semantic_tokens(
    db: &TixDatabase,
    ctx: &Ctx,
    params: SemanticTokensParams,
) -> Deferred<Option<SemanticTokensResult>> {
    // Embedded regions come from inference.
    let embedded = ctx.embedded_highlight;
    let need = match embedded {
        EmbeddedHighlight::Off => Need::Syntax,
        EmbeddedHighlight::Tokens | EmbeddedHighlight::Client => Need::Inference,
    };
    let snap = snapshot(db, &params.text_document.uri, need);
    defer(snap, move |snap, root| {
        let data = crate::semantic_tokens::semantic_tokens(snap, root, embedded);
        Some(SemanticTokensResult::Tokens(SemanticTokens {
            result_id: None,
            data,
        }))
    })
}

pub fn embedded_regions(
    db: &TixDatabase,
    _: &Ctx,
    params: EmbeddedRegionsParams,
) -> Deferred<Option<Vec<RegionInfo>>> {
    let snap = snapshot(db, &params.text_document.uri, Need::Inference);
    defer(snap, |snap, root| {
        let regions = crate::embedded::regions(snap, root);
        let lines = &snap.syntax.line_index;
        Some(regions.iter().map(|r| region_info(r, lines)).collect())
    })
}

pub fn inlay_hint(
    db: &TixDatabase,
    ctx: &Ctx,
    params: InlayHintParams,
) -> Deferred<Option<Vec<InlayHint>>> {
    if !ctx.inlay_hints {
        return ready(Some(Vec::new()));
    }
    let snap = snapshot(db, &params.text_document.uri, Need::Inference);
    defer(snap, move |snap, root| {
        Some(crate::inlay_hint::inlay_hints(snap, params.range, root))
    })
}

pub fn code_action(
    db: &TixDatabase,
    _: &Ctx,
    params: CodeActionParams,
) -> Deferred<Option<CodeActionResponse>> {
    let snap = snapshot(db, &params.text_document.uri, Need::Inference);
    defer(snap, move |snap, root| {
        let actions = crate::code_actions::code_actions(snap, &params, root);
        if actions.is_empty() {
            return None;
        }
        Some(actions)
    })
}

/// Searches the project index (project includes + open files), through
/// queries.
pub fn workspace_symbol(
    db: &TixDatabase,
    _: &Ctx,
    params: WorkspaceSymbolParams,
) -> Deferred<Option<WorkspaceSymbolResponse>> {
    let symbols = crate::db::workspace_symbols(db, &params.query);
    ready(Some(WorkspaceSymbolResponse::Flat(symbols)))
}

/// `tix.debug.panic`: a handler that always panics, for tests of the
/// server's panic isolation.
#[cfg(feature = "test_support")]
pub fn debug_panic(
    _: &TixDatabase,
    _: &Ctx,
    _: ExecuteCommandParams,
) -> Deferred<Option<serde_json::Value>> {
    panic!("tix.debug.panic");
}

/// `tix.debug.hold [uri]`: snapshots the file like a feature handler, then
/// blocks phase 2 on the server's gate, for tests that slow feature code
/// doesn't block edits.
#[cfg(feature = "test_support")]
pub fn debug_hold(
    db: &TixDatabase,
    _: &Ctx,
    params: ExecuteCommandParams,
) -> Deferred<Option<serde_json::Value>> {
    let uri = params
        .arguments
        .first()
        .and_then(|v| serde_json::from_value::<Url>(v.clone()).ok());
    let snap = uri.and_then(|uri| snapshot(db, &uri, Need::Inference));
    let gate = db.gate();

    Box::new(move || {
        if let Some(gate) = gate {
            gate.hold(|| {});
        }
        // Reading the snapshot after the hold keeps it alive meanwhile,
        // like a slow feature.
        Some(serde_json::json!({ "snapshot": snap.is_some() }))
    })
}

#[cfg(test)]
mod tests;
