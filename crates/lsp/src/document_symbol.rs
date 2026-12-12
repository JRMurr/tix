// ==============================================================================
// textDocument/documentSymbol — outline of names in the file
// ==============================================================================
//
// Walks the lowered Module AST to produce a hierarchical list of symbols
// (let bindings, attrset fields, function definitions) for the editor's
// outline view and breadcrumbs.

use lsp_types::DocumentSymbol;

use crate::state::FileSnapshot;

pub fn document_symbols(analysis: &FileSnapshot, root: &rnix::Root) -> Vec<DocumentSymbol> {
    crate::db::outline(&crate::db::OutlineSource {
        module: &analysis.syntax.module,
        source_map: &analysis.syntax.source_map,
        line_index: &analysis.syntax.line_index,
        root,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::test_util::TestAnalysis;
    use lsp_types::SymbolKind;

    fn get_symbols(src: &str) -> Vec<DocumentSymbol> {
        let t = TestAnalysis::new(src);
        let analysis = t.snapshot();
        document_symbols(&analysis, &t.root)
    }

    fn names(symbols: &[DocumentSymbol]) -> Vec<&str> {
        let mut n: Vec<&str> = symbols.iter().map(|s| s.name.as_str()).collect();
        n.sort();
        n
    }

    #[test]
    fn let_bindings_produce_variable_symbols() {
        let symbols = get_symbols(r#"let x = 1; y = "hello"; in x"#);
        assert_eq!(symbols.len(), 2);
        assert_eq!(names(&symbols), vec!["x", "y"]);
        assert!(symbols.iter().all(|s| s.kind == SymbolKind::VARIABLE));
    }

    #[test]
    fn attrset_fields_produce_property_symbols() {
        let symbols = get_symbols("{ a = 1; b = 2; }");
        assert_eq!(symbols.len(), 2);
        assert_eq!(names(&symbols), vec!["a", "b"]);
        assert!(symbols.iter().all(|s| s.kind == SymbolKind::PROPERTY));
    }

    #[test]
    fn nested_attrset_has_children() {
        let symbols = get_symbols("{ a = 1; b = { c = 2; }; }");
        assert_eq!(symbols.len(), 2);
        assert_eq!(names(&symbols), vec!["a", "b"]);
        let b = symbols.iter().find(|s| s.name == "b").unwrap();
        let children = b.children.as_ref().expect("b should have children");
        assert_eq!(children.len(), 1);
        assert_eq!(children[0].name, "c");
        assert_eq!(children[0].kind, SymbolKind::PROPERTY);
    }

    #[test]
    fn lambda_binding_is_function_kind() {
        let symbols = get_symbols("let f = x: x; in f");
        assert_eq!(symbols.len(), 1);
        assert_eq!(symbols[0].name, "f");
        assert_eq!(symbols[0].kind, SymbolKind::FUNCTION);
    }

    #[test]
    fn plain_literal_produces_no_symbols() {
        let symbols = get_symbols("42");
        assert!(symbols.is_empty());
    }
}
