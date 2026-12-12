// ==============================================================================
// Handler tests: real request handlers against a test database
// ==============================================================================
//
// Feature unit tests build full-inference snapshots, so they can't notice a
// handler that asks the database for too little (`Need::Syntax` where the
// feature reads inference). These call the handlers themselves.

use std::path::PathBuf;

use indoc::indoc;
use lang_check::aliases::TypeAliasRegistry;
use rustc_hash::FxHashMap as HashMap;

use super::*;
use crate::project_config::{ContextConfig, ProjectConfig};
use crate::test_util::{parse_markers, TempProject, TestDb};

type Handler<P, T> = fn(&TixDatabase, &Ctx, P) -> Deferred<T>;

/// Both handler phases, as the server runs them.
fn call<P, T>(db: &TixDatabase, handler: Handler<P, T>, params: P) -> T {
    let deferred = handler(db, &Ctx::for_tests(), params);
    deferred()
}

const MAIN: &str = "main.nix";

/// A project on disk with `main.nix` open.
struct Fixture {
    project: TempProject,
    db: TestDb,
    path: PathBuf,
    uri: Url,
    text: String,
}

/// NixOS-module context stub; `@source` points into `steam.nix`.
const NIXOS_STUB: &str = indoc! {"
    type NixosConfig = {
      programs: {
        steam: {
          ## Whether to enable steam.
          @source nixpkgs:steam.nix:2:3
          enable: bool,
        },
      },
    };
    val config :: NixosConfig;
"};

const NIXOS_MODULE: &str = indoc! {"
    { config, ... }:
    let
      steam = config.programs.steam;
      pick = a: b: if a then b else b;
    in
    {
      programs.steam.enable = pick steam.enable true;
    #                ^1
    }
"};

const IMPORT_LIB: &str = indoc! {r#"
    { add = a: b: a + b; greet = name: "hi ${name}"; }
"#};

const IMPORT_MAIN: &str = indoc! {"
    let
      lib = import ./lib.nix;
      sum = lib.add 1 2;
      /** type: id :: a -> a */
      id = x: x;
    in
    {
      inherit sum;
      msg = lib.greet \"nix\";
      same = id sum;
      nested = { inner = sum; }.inner;
    }
"};

impl Fixture {
    fn new(files: &[(&str, &str)], context_stubs: Option<&str>) -> Self {
        let project = TempProject::new(files);
        let root = project.root_dir();

        let mut registry = TypeAliasRegistry::new();
        registry.set_source_root("nixpkgs", root.clone());

        let mut context = HashMap::default();
        if let Some(stubs) = context_stubs {
            project.write_file("context.tix", stubs);
            context.insert(
                "module".to_string(),
                ContextConfig {
                    includes: vec![MAIN.to_string()],
                    excludes: vec![],
                    stubs: vec!["context.tix".to_string()],
                },
            );
        }
        let config = ProjectConfig {
            stubs: Default::default(),
            context,
            project: None,
            diagnostics: None,
        };
        let mut db = TestDb::with_project(registry, &config, &root);

        let path = project.path(MAIN);
        let text = project.read_file(MAIN);
        db.update_file(path.clone(), text.clone());
        let uri = Url::from_file_path(&path).unwrap();

        Self {
            project,
            db,
            path,
            uri,
            text,
        }
    }

    fn nixos() -> Self {
        Self::new(
            &[
                (MAIN, NIXOS_MODULE),
                ("steam.nix", "{\n  options.programs.steam.enable = 1;\n}\n"),
            ],
            Some(NIXOS_STUB),
        )
    }

    fn imports() -> Self {
        Self::new(&[(MAIN, IMPORT_MAIN), ("lib.nix", IMPORT_LIB)], None)
    }

    fn single(src: &str) -> Self {
        Self::new(&[(MAIN, src)], None)
    }

    fn db(&self) -> &TixDatabase {
        &self.db.db
    }

    fn doc_pos(&self, position: Position) -> TextDocumentPositionParams {
        TextDocumentPositionParams {
            text_document: TextDocumentIdentifier {
                uri: self.uri.clone(),
            },
            position,
        }
    }

    fn position(&self, offset: u32) -> Position {
        file_snapshot(self.db(), &self.path, Need::Syntax)
            .syntax
            .line_index
            .position(offset)
    }
}

/// Regression: `goto_definition` built a syntax-only snapshot, so config
/// option keys never resolved to their `@source`.
#[test]
fn definition_of_config_option_key() {
    let f = Fixture::nixos();
    let pos = f.position(parse_markers(&f.text)[&1]);

    let params = GotoDefinitionParams {
        text_document_position_params: f.doc_pos(pos),
        work_done_progress_params: Default::default(),
        partial_result_params: Default::default(),
    };
    let result = call(f.db(), goto_definition, params);

    let Some(GotoDefinitionResponse::Scalar(loc)) = result else {
        panic!("expected one location, got {result:?}");
    };
    assert_eq!(
        loc.uri.to_file_path().ok(),
        Some(f.project.path("steam.nix"))
    );
    assert_eq!(loc.range.start, Position::new(1, 2));
}

mod hegel_tests {
    //! Each position-based handler answers what its feature function
    //! answers on a full-inference snapshot. Results are compared as-is:
    //! with an inline background spawner, completion sees the newest check
    //! too, so nothing needs normalizing.

    use hegel::generators;
    use hegel::TestCase;

    use super::*;

    const CASES: u64 = 200;
    const NEW_NAME: &str = "renamed";

    fn fixture(tc: &TestCase) -> Fixture {
        match tc.draw(generators::integers::<u8>().max_value(2)) {
            0 => Fixture::nixos(),
            1 => Fixture::imports(),
            _ => Fixture::single(&tc.draw(crate::pbt::nix_source())),
        }
    }

    fn whole_file(f: &Fixture) -> Range {
        Range::new(Position::new(0, 0), f.position(f.text.len() as u32))
    }

    /// One position inside each non-trivia token, so every fixture's
    /// config option keys are always probed.
    fn token_positions(tc: &TestCase, f: &Fixture) -> Vec<Position> {
        let root = rnix::Root::parse(&f.text).tree();
        root.syntax()
            .descendants_with_tokens()
            .filter_map(|el| el.into_token())
            .filter(|token| !token.kind().is_trivia())
            .map(|token| {
                let range = token.text_range();
                let len = u32::from(range.len()).saturating_sub(1);
                let delta = tc.draw(generators::integers::<u32>().max_value(len));
                f.position(u32::from(range.start()) + delta)
            })
            .collect()
    }

    #[hegel::test(test_cases = CASES)]
    fn handlers_match_full_inference(tc: TestCase) {
        let f = fixture(&tc);
        for pos in token_positions(&tc, &f) {
            assert_position_handlers(&f, pos);
        }
        assert_inlay_hints(&f);
    }

    fn assert_position_handlers(f: &Fixture, pos: Position) {
        let db = f.db();
        let snap = file_snapshot(db, &f.path, Need::Inference);
        let root = snap.syntax.parsed.tree();
        let registry = Config::get(db).registry(db);
        let doc_pos = f.doc_pos(pos);

        let hover_params = HoverParams {
            text_document_position_params: doc_pos.clone(),
            work_done_progress_params: Default::default(),
        };
        assert_eq!(
            call(db, hover, hover_params),
            crate::hover::hover(&snap, pos, &root, &registry.docs),
            "hover at {pos:?}"
        );

        let def_params = || GotoDefinitionParams {
            text_document_position_params: doc_pos.clone(),
            work_done_progress_params: Default::default(),
            partial_result_params: Default::default(),
        };
        let definition =
            crate::goto_def::goto_definition(&DbSources(db), &registry, &snap, pos, &f.uri, &root);
        assert_eq!(
            call(db, goto_definition, def_params()),
            definition.map(GotoDefinitionResponse::Scalar),
            "definition at {pos:?}"
        );

        let type_defs = crate::type_def::goto_type_definition(&snap, pos, &root, &registry);
        assert_eq!(
            call(db, goto_type_definition, def_params()),
            (!type_defs.is_empty()).then_some(GotoDefinitionResponse::Array(type_defs)),
            "typeDefinition at {pos:?}"
        );

        let ref_params = ReferenceParams {
            text_document_position: doc_pos.clone(),
            context: ReferenceContext {
                include_declaration: true,
            },
            work_done_progress_params: Default::default(),
            partial_result_params: Default::default(),
        };
        assert_eq!(
            call(db, references, ref_params),
            Some(crate::references::find_references_cross_file(
                &DbSources(db),
                &snap,
                pos,
                &f.uri,
                &root,
                true
            )),
            "references at {pos:?}"
        );

        let highlight_params = DocumentHighlightParams {
            text_document_position_params: doc_pos.clone(),
            work_done_progress_params: Default::default(),
            partial_result_params: Default::default(),
        };
        assert_eq!(
            call(db, document_highlight, highlight_params),
            Some(crate::document_highlight::document_highlight(
                &snap, pos, &root
            )),
            "documentHighlight at {pos:?}"
        );

        assert_eq!(
            call(db, prepare_rename, doc_pos.clone()),
            crate::rename::prepare_rename(&snap, pos, &root),
            "prepareRename at {pos:?}"
        );

        let rename_params = RenameParams {
            text_document_position: doc_pos.clone(),
            new_name: NEW_NAME.to_string(),
            work_done_progress_params: Default::default(),
        };
        let cross_file = crate::rename::CrossFile {
            sources: &DbSources(db),
            path: &f.path,
        };
        assert_eq!(
            call(db, rename, rename_params),
            crate::rename::rename(&snap, pos, NEW_NAME, &f.uri, &root, Some(cross_file)),
            "rename at {pos:?}"
        );

        let sig_params = SignatureHelpParams {
            context: None,
            text_document_position_params: doc_pos.clone(),
            work_done_progress_params: Default::default(),
        };
        assert_eq!(
            call(db, signature_help, sig_params),
            crate::signature_help::signature_help(&snap, pos, &root),
            "signatureHelp at {pos:?}"
        );

        let completion_params = CompletionParams {
            text_document_position: doc_pos.clone(),
            work_done_progress_params: Default::default(),
            partial_result_params: Default::default(),
            context: None,
        };
        assert_eq!(
            call(db, completion, completion_params),
            crate::completion::completion(
                &snap,
                pos,
                &root,
                &registry.docs,
                &snap.syntax.line_index,
                Some(&f.path),
            ),
            "completion at {pos:?}"
        );

        let action_params = CodeActionParams {
            text_document: doc_pos.text_document.clone(),
            range: Range::new(pos, pos),
            context: CodeActionContext::default(),
            work_done_progress_params: Default::default(),
            partial_result_params: Default::default(),
        };
        let actions = crate::code_actions::code_actions(&snap, &action_params, &root);
        assert_eq!(
            call(db, code_action, action_params),
            (!actions.is_empty()).then_some(actions),
            "codeAction at {pos:?}"
        );
    }

    fn assert_inlay_hints(f: &Fixture) {
        let db = f.db();
        let snap = file_snapshot(db, &f.path, Need::Inference);
        let root = snap.syntax.parsed.tree();
        let range = whole_file(f);
        let hint_params = InlayHintParams {
            work_done_progress_params: Default::default(),
            text_document: TextDocumentIdentifier { uri: f.uri.clone() },
            range,
        };
        // `InlayHint` has no `PartialEq`.
        let hints = call(db, inlay_hint, hint_params);
        let expected = Some(crate::inlay_hint::inlay_hints(&snap, range, &root));
        assert_eq!(
            serde_json::to_value(hints).unwrap(),
            serde_json::to_value(expected).unwrap(),
            "inlayHint"
        );
    }
}
