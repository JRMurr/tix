// ==============================================================================
// workspace/symbol tests
// ==============================================================================
//
// The search itself lives in `db::symbols` (`workspace_symbols`): it runs
// over the project index, so never-opened project files are searched too.

#[cfg(test)]
mod tests {
    use crate::db::{match_quality, workspace_symbols, MatchQuality, TixDatabase};
    use crate::test_util::temp_path;
    use lang_check::aliases::TypeAliasRegistry;
    use lsp_types::{SymbolInformation, SymbolKind};

    /// Open `files` in a fresh database and query workspace symbols.
    fn query_workspace(files: &[(&str, &str)], query: &str) -> Vec<SymbolInformation> {
        let mut db = TixDatabase::new(TypeAliasRegistry::default());
        for (name, src) in files {
            db.open(&temp_path(name), (*src).into());
        }
        workspace_symbols(&db, query)
    }

    #[test]
    fn empty_query_returns_all_symbols() {
        let results = query_workspace(&[("a.nix", "let x = 1; y = 2; in x")], "");
        let names: Vec<&str> = results.iter().map(|s| s.name.as_str()).collect();
        assert!(names.contains(&"x"), "should contain x, got: {names:?}");
        assert!(names.contains(&"y"), "should contain y, got: {names:?}");
    }

    #[test]
    fn filters_by_substring() {
        let results = query_workspace(&[("a.nix", "let fooBar = 1; bazQux = 2; in fooBar")], "bar");
        let names: Vec<&str> = results.iter().map(|s| s.name.as_str()).collect();
        assert!(
            names.contains(&"fooBar"),
            "fooBar should match 'bar' substring, got: {names:?}"
        );
        assert!(
            !names.contains(&"bazQux"),
            "bazQux should not match 'bar', got: {names:?}"
        );
    }

    #[test]
    fn case_insensitive_match() {
        let results = query_workspace(&[("a.nix", "let MyFunc = x: x; in MyFunc")], "myfunc");
        let names: Vec<&str> = results.iter().map(|s| s.name.as_str()).collect();
        assert!(
            names.contains(&"MyFunc"),
            "case-insensitive match should find MyFunc, got: {names:?}"
        );
    }

    #[test]
    fn aggregates_across_files() {
        let results = query_workspace(
            &[
                ("a.nix", "let alpha = 1; in alpha"),
                ("b.nix", "let bravo = 2; in bravo"),
            ],
            "",
        );
        let names: Vec<&str> = results.iter().map(|s| s.name.as_str()).collect();
        assert!(names.contains(&"alpha"), "should contain alpha from a.nix");
        assert!(names.contains(&"bravo"), "should contain bravo from b.nix");
    }

    #[test]
    fn exact_match_sorts_before_prefix() {
        let results = query_workspace(&[("a.nix", "let id = 1; identity = 2; in id")], "id");
        let names: Vec<&str> = results.iter().map(|s| s.name.as_str()).collect();
        // "id" is an exact match; "identity" is a prefix match.
        // Exact should come first.
        let id_pos = names.iter().position(|n| *n == "id");
        let identity_pos = names.iter().position(|n| *n == "identity");
        assert!(
            id_pos < identity_pos,
            "exact match 'id' should come before prefix match 'identity', got: {names:?}"
        );
    }

    #[test]
    fn prefix_match_sorts_before_substring() {
        let results = query_workspace(
            &[("a.nix", "let fooHelper = 1; myFoo = 2; in fooHelper")],
            "foo",
        );
        let names: Vec<&str> = results.iter().map(|s| s.name.as_str()).collect();
        let prefix_pos = names.iter().position(|n| *n == "fooHelper");
        let substr_pos = names.iter().position(|n| *n == "myFoo");
        assert!(
            prefix_pos.is_some() && substr_pos.is_some(),
            "both should be present, got: {names:?}"
        );
        assert!(
            prefix_pos < substr_pos,
            "prefix match should come before substring match, got: {names:?}"
        );
    }

    #[test]
    fn nested_attrset_children_are_flattened() {
        let results = query_workspace(&[("a.nix", "{ outer = { inner = 42; }; }")], "inner");
        let names: Vec<&str> = results.iter().map(|s| s.name.as_str()).collect();
        assert!(
            names.contains(&"inner"),
            "nested child should be flattened into results, got: {names:?}"
        );
        // The container_name for "inner" should be "outer".
        let inner = results.iter().find(|s| s.name == "inner").unwrap();
        assert_eq!(
            inner.container_name.as_deref(),
            Some("outer"),
            "inner's container should be outer"
        );
    }

    #[test]
    fn symbol_kinds_preserved() {
        let results = query_workspace(&[("a.nix", "let f = x: x; y = 1; in f y")], "");
        let func = results.iter().find(|s| s.name == "f").unwrap();
        assert_eq!(
            func.kind,
            SymbolKind::FUNCTION,
            "lambda binding should be FUNCTION"
        );

        let var = results.iter().find(|s| s.name == "y").unwrap();
        assert_eq!(
            var.kind,
            SymbolKind::VARIABLE,
            "let binding should be VARIABLE"
        );
    }

    #[test]
    fn no_match_returns_empty() {
        let results = query_workspace(&[("a.nix", "let x = 1; in x")], "zzzznotfound");
        assert!(results.is_empty(), "non-matching query should return empty");
    }

    #[test]
    fn match_quality_fn_works_correctly() {
        assert_eq!(match_quality("foo", "foo"), Some(MatchQuality::Exact));
        assert_eq!(match_quality("foobar", "foo"), Some(MatchQuality::Prefix));
        assert_eq!(
            match_quality("barfoo", "foo"),
            Some(MatchQuality::Substring)
        );
        assert_eq!(match_quality("bar", "foo"), None);
        assert_eq!(match_quality("anything", ""), Some(MatchQuality::Substring));
    }
}
