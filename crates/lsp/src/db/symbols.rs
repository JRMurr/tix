// ==============================================================================
// Symbol indexes: per-file outline and workspace symbol search
// ==============================================================================
//
// Syntax only. `file_symbols` flattens a file's outline into the entries
// `workspace/symbol` returns; it re-runs when the file's text changes (the
// ranges move) and nothing else. `workspace_symbols` filters the workspace
// files' entries by query and is not memoized: queries are one-off strings.

use std::sync::Arc;

use lang_ast::{BindingValue, Expr, ExprId, Module, ModuleSourceMap, NameId};
use lsp_types::{DocumentSymbol, Location, Range, SymbolInformation, SymbolKind, Url};
use smol_str::SmolStr;

use super::inputs::SourceFile;
use super::project::workspace_files;
use super::source::{line_index, parse, syntax, syntax_untracked};
use super::Db;
use crate::convert::LineIndex;

/// Maximum number of workspace symbols returned. Prevents flooding the
/// editor with thousands of symbols when the query is short or empty.
pub const MAX_WORKSPACE_SYMBOLS: usize = 200;

/// What [`outline`] reads.
pub struct OutlineSource<'a> {
    pub module: &'a Module,
    pub source_map: &'a ModuleSourceMap,
    pub line_index: &'a LineIndex,
    pub root: &'a rnix::Root,
}

/// One flattened outline entry.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FileSymbol {
    pub name: SmolStr,
    pub kind: SymbolKind,
    /// Range of the name (the outline's selection range).
    pub range: Range,
    /// Name of the enclosing symbol, if nested.
    pub container: Option<SmolStr>,
}

#[salsa::tracked(returns(ref))]
pub fn file_symbols(db: &dyn Db, file: SourceFile) -> Arc<[FileSymbol]> {
    if file.open(db) {
        let syntax = syntax(db, file);
        let root = parse(db, file).tree();
        return symbols_of(&OutlineSource {
            module: &syntax.module(db).module,
            source_map: syntax.source_map(db),
            line_index: line_index(db, file),
            root: &root,
        });
    }

    // Closed project files: nothing memoized but the symbols (see `with_module`).
    let text = file.text(db).unwrap_or_default();
    let syntax = syntax_untracked(db, &text);
    symbols_of(&OutlineSource {
        module: &syntax.module.module,
        source_map: &syntax.source_map,
        line_index: &LineIndex::new(text),
        root: &syntax.parsed.tree(),
    })
}

fn symbols_of(src: &OutlineSource) -> Arc<[FileSymbol]> {
    let mut out = Vec::new();
    flatten(&outline(src), None, &mut out);
    out.into()
}

fn flatten(symbols: &[DocumentSymbol], container: Option<&str>, out: &mut Vec<FileSymbol>) {
    for sym in symbols {
        out.push(FileSymbol {
            name: SmolStr::new(&sym.name),
            kind: sym.kind,
            range: sym.selection_range,
            container: container.map(SmolStr::new),
        });
        if let Some(children) = &sym.children {
            flatten(children, Some(&sym.name), out);
        }
    }
}

/// Symbols of all workspace files (project + open) matching `query`:
/// case-insensitive substring, exact matches first, then prefix, then
/// substring, alphabetical within each tier. Empty query matches all.
#[allow(deprecated)] // SymbolInformation.deprecated is deprecated but required
pub fn workspace_symbols(db: &dyn Db, query: &str) -> Vec<SymbolInformation> {
    let query_lower = query.to_lowercase();
    let mut results: Vec<(SymbolInformation, MatchQuality)> = Vec::new();

    for &file in workspace_files(db).iter() {
        let Ok(uri) = Url::from_file_path(file.path(db)) else {
            continue;
        };
        for sym in file_symbols(db, file).iter() {
            let Some(quality) = match_quality(&sym.name.to_lowercase(), &query_lower) else {
                continue;
            };
            results.push((
                SymbolInformation {
                    name: sym.name.to_string(),
                    kind: sym.kind,
                    tags: None,
                    deprecated: None,
                    location: Location::new(uri.clone(), sym.range),
                    container_name: sym.container.as_ref().map(SmolStr::to_string),
                },
                quality,
            ));
        }
    }

    results.sort_by(|(a, qa), (b, qb)| qa.cmp(qb).then_with(|| a.name.cmp(&b.name)));
    results
        .into_iter()
        .take(MAX_WORKSPACE_SYMBOLS)
        .map(|(sym, _)| sym)
        .collect()
}

/// How well a symbol name matches the query. Lower sorts first.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) enum MatchQuality {
    /// Name equals the query exactly (case-insensitive).
    Exact,
    /// Name starts with the query (case-insensitive).
    Prefix,
    /// Name contains the query as a substring (case-insensitive).
    Substring,
}

/// How well `name_lower` matches `query_lower`; `None` if it doesn't.
pub(crate) fn match_quality(name_lower: &str, query_lower: &str) -> Option<MatchQuality> {
    if query_lower.is_empty() {
        // Empty query matches everything; treat as substring quality so
        // sorting is stable (all symbols are "equally matched").
        return Some(MatchQuality::Substring);
    }
    if name_lower == query_lower {
        Some(MatchQuality::Exact)
    } else if name_lower.starts_with(query_lower) {
        Some(MatchQuality::Prefix)
    } else if name_lower.contains(query_lower) {
        Some(MatchQuality::Substring)
    } else {
        None
    }
}

// =============================================================================
// Outline (shared with textDocument/documentSymbol)
// =============================================================================

/// Hierarchical outline of a file: let bindings, attrset fields, functions.
pub fn outline(src: &OutlineSource) -> Vec<DocumentSymbol> {
    let mut symbols = Vec::new();
    collect_symbols(src, src.module.entry_expr, &mut symbols);
    symbols
}

/// Recursively collect symbols from an expression.
fn collect_symbols(src: &OutlineSource, expr_id: ExprId, out: &mut Vec<DocumentSymbol>) {
    match &src.module[expr_id] {
        Expr::LetIn { bindings, body } => {
            collect_binding_symbols(src, &bindings.statics, false, out);
            collect_symbols(src, *body, out);
        }
        Expr::AttrSet { bindings, .. } => {
            collect_binding_symbols(src, &bindings.statics, true, out);
        }
        // For other expression types, just recurse into children to find
        // nested let-in or attrset expressions.
        other => {
            other.walk_child_exprs(|child| {
                collect_symbols(src, child, out);
            });
        }
    }
}

/// Emit a symbol for each static binding in a let-in or attrset.
#[allow(deprecated)]
fn collect_binding_symbols(
    src: &OutlineSource,
    statics: &[(NameId, BindingValue)],
    is_attrset: bool,
    out: &mut Vec<DocumentSymbol>,
) {
    use rowan::ast::AstNode;

    for &(name_id, ref binding_value) in statics {
        let name = &src.module[name_id];
        let name_text = name.text.to_string();

        // Determine symbol kind from the binding value expression.
        let (kind, value_expr_id) = match binding_value {
            BindingValue::Expr(expr_id) => {
                let kind = match &src.module[*expr_id] {
                    Expr::Lambda { .. } => SymbolKind::FUNCTION,
                    _ if is_attrset => SymbolKind::PROPERTY,
                    _ => SymbolKind::VARIABLE,
                };
                (kind, Some(*expr_id))
            }
            BindingValue::Inherit(_) => {
                let kind = if is_attrset {
                    SymbolKind::PROPERTY
                } else {
                    SymbolKind::VARIABLE
                };
                (kind, None)
            }
            // InheritFrom is a synthetic entry; skip it.
            BindingValue::InheritFrom(_) => continue,
        };

        // Get the name's source range for selection_range.
        let selection_range = match src.source_map.nodes_for_name(name_id).next() {
            Some(ptr) => {
                let node = ptr.to_node(src.root.syntax());
                src.line_index.range(node.text_range())
            }
            None => continue,
        };

        // For the full symbol range, combine the name range with the value
        // expression's range (if available).
        let range = match value_expr_id.and_then(|eid| src.source_map.node_for_expr(eid)) {
            Some(val_ptr) => {
                let val_node = val_ptr.to_node(src.root.syntax());
                let val_range = src.line_index.range(val_node.text_range());
                // Combine: earliest start to latest end.
                Range::new(
                    std::cmp::min_by(selection_range.start, val_range.start, |a, b| {
                        (a.line, a.character).cmp(&(b.line, b.character))
                    }),
                    std::cmp::max_by(selection_range.end, val_range.end, |a, b| {
                        (a.line, a.character).cmp(&(b.line, b.character))
                    }),
                )
            }
            None => selection_range,
        };

        // Recurse into nested attrset values for children.
        let children = match value_expr_id {
            Some(eid) if matches!(&src.module[eid], Expr::AttrSet { .. }) => {
                let mut child_symbols = Vec::new();
                collect_symbols(src, eid, &mut child_symbols);
                if child_symbols.is_empty() {
                    None
                } else {
                    Some(child_symbols)
                }
            }
            _ => None,
        };

        out.push(DocumentSymbol {
            name: name_text,
            detail: None,
            kind,
            tags: None,
            deprecated: None,
            range,
            selection_range,
            children,
        });
    }
}
