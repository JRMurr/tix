// =============================================================================
// gen-stubs: Auto-generate .tix declaration files from external sources
// =============================================================================
//
// Currently supports NixOS option tree extraction. The architecture is designed
// to accommodate future sources (pkgs, lib, home-manager) via additional
// subcommands.

use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::Command;

use serde::Deserialize;

use lang_ty::needs_quoting;

// =============================================================================
// @source annotation helpers
// =============================================================================

/// Try to format a `NixPosition` as an `@source` annotation string.
/// If `explicit` is unset, fall back to the source root registered under
/// `id`. Evaluating options from a different nixpkgs than the one
/// `--source-root` points at makes every option position miss the root, so
/// `@source` annotations would be silently dropped.
fn eval_source_or_root(
    explicit: &Option<PathBuf>,
    source_roots: &[(String, PathBuf)],
    id: &str,
) -> Option<PathBuf> {
    if explicit.is_some() {
        return explicit.clone();
    }
    let (_, root) = source_roots.iter().find(|(rid, _)| rid == id)?;
    eprintln!(
        "No --{id} given; evaluating from --source-root {id}={} so @source annotations line up",
        root.display()
    );
    Some(root.clone())
}

///
/// Strips the absolute path against configured source roots to produce a
/// relative annotation like `@source nixpkgs:lib/trivial.nix:61:8`.
/// Returns `None` if no source root matches the position's file path.
fn format_source_annotation(
    pos: &NixPosition,
    source_roots: &[(String, PathBuf)],
    indent: &str,
) -> Option<String> {
    let file_path = Path::new(&pos.file);
    for (id, root) in source_roots {
        if let Ok(relative) = file_path.strip_prefix(root) {
            let relative = relative.display();
            return Some(format!(
                "{indent}@source {id}:{relative}:{}:{}",
                pos.line, pos.column
            ));
        }
    }
    None
}

/// Convenience: emit `@source` for an optional `NixPosition`, pushing to lines if matched.
fn maybe_emit_source(
    pos: Option<&NixPosition>,
    source_roots: &[(String, PathBuf)],
    indent: &str,
    lines: &mut Vec<String>,
) {
    if let Some(pos) = pos {
        if let Some(annotation) = format_source_annotation(pos, source_roots, indent) {
            lines.push(annotation);
        }
    }
}

// =============================================================================
// NixOS Option JSON Schema
// =============================================================================
//
// These types mirror the JSON structure produced by tools/extract-options.nix.
// The option tree is a recursive structure where each node is either a leaf
// option (with type info) or a namespace containing children.

/// Source position from `builtins.unsafeGetAttrPos`, as serialized in JSON
/// from the Nix extraction scripts.
#[derive(Debug, Deserialize, PartialEq, Clone, Default)]
pub struct NixPosition {
    pub file: String,
    pub line: u32,
    pub column: u32,
}

#[derive(Debug, Deserialize, PartialEq, Clone)]
#[serde(untagged)]
pub enum OptionNode {
    Option(OptionLeaf),
    Namespace(NamespaceNode),
}

#[derive(Debug, Deserialize, PartialEq, Clone)]
pub struct OptionLeaf {
    #[serde(rename = "_isOption")]
    pub _is_option: bool, // always true
    #[serde(rename = "typeInfo")]
    pub type_info: NixosTypeInfo,
    /// NixOS option description text, extracted from the option declaration.
    #[serde(default)]
    pub description: Option<String>,
    /// True when the NixOS option has any `default` declared. We cannot
    /// evaluate the default at extraction time (native Nix errors are
    /// uncatchable), so the Rust code applies a heuristic: for `nullOr`
    /// wrapping a "set-like" inner type (submodule, attrsOf, anything), a
    /// default almost always means non-null (`{}`), so we strip `| null`.
    #[serde(default, rename = "hasDefault")]
    pub has_default: bool,
    #[serde(default)]
    pub pos: Option<NixPosition>,
}

/// The extractor's output: the option tree plus one record per distinct
/// submodule, which `submoduleRef` types refer to by key. Older extractor
/// output (a bare option tree) has no submodules.
#[derive(Debug, Deserialize, PartialEq, Default, Clone)]
pub struct OptionTree {
    #[serde(rename = "_tixOptions")]
    pub options: Options,
    #[serde(default, rename = "_tixSubmodules")]
    pub submodules: std::collections::BTreeMap<String, SubmoduleRecord>,
    /// Key of the option set itself, for submodules holding all of it.
    #[serde(default, rename = "_tixRootKey")]
    pub root_key: Option<String>,
}

pub type Options = std::collections::BTreeMap<String, OptionNode>;

#[derive(Debug, Deserialize, PartialEq, Clone)]
pub struct SubmoduleRecord {
    /// Option path of the first use (`<name>` / `*` for attrsOf / listOf
    /// elements); names the record's alias.
    pub path: Vec<String>,
    pub options: Options,
}

impl OptionTree {
    pub fn plain(options: Options) -> Self {
        OptionTree {
            options,
            ..Default::default()
        }
    }

    fn parse(data: &[u8]) -> Result<Self, serde_json::Error> {
        #[derive(Deserialize)]
        #[serde(untagged)]
        enum Either {
            Tree(OptionTree),
            Plain(Options),
        }
        Ok(match serde_json::from_slice(data)? {
            Either::Tree(tree) => tree,
            Either::Plain(options) => OptionTree::plain(options),
        })
    }
}

#[derive(Debug, Deserialize, PartialEq, Clone)]
pub struct NamespaceNode {
    #[serde(rename = "_isOption")]
    pub _is_option: bool, // always false
    pub children: std::collections::BTreeMap<String, OptionNode>,
    #[serde(default)]
    pub pos: Option<NixPosition>,
}

/// Type representation extracted from NixOS option declarations.
/// Each variant maps to a NixOS `types.*` constructor.
#[derive(Debug, Deserialize, PartialEq, Clone)]
#[serde(tag = "type")]
pub enum NixosTypeInfo {
    #[serde(rename = "primitive")]
    Primitive { value: String },
    #[serde(rename = "package")]
    Package,
    #[serde(rename = "list")]
    List { elem: Box<NixosTypeInfo> },
    #[serde(rename = "attrsOf")]
    AttrsOf { elem: Box<NixosTypeInfo> },
    #[serde(rename = "nullOr")]
    NullOr { elem: Box<NixosTypeInfo> },
    #[serde(rename = "union")]
    Union { members: Vec<NixosTypeInfo> },
    #[serde(rename = "enum")]
    Enum,
    #[serde(rename = "submodule")]
    Submodule {
        options: std::collections::BTreeMap<String, OptionNode>,
    },
    /// A submodule's record, by key into [`OptionTree::submodules`].
    #[serde(rename = "submoduleRef")]
    SubmoduleRef { key: String },
    #[serde(rename = "function")]
    Function { result: Box<NixosTypeInfo> },
    #[serde(rename = "anything")]
    Anything,
}

// =============================================================================
// Type → .tix Syntax Conversion
// =============================================================================
//
// Converts extracted NixOS types into .tix type expression strings. Handles
// operator precedence: arrows bind loosest, then unions, then intersections,
// then atoms. Parentheses are inserted only when necessary.

/// Precedence levels for .tix type expressions.
#[derive(PartialEq, Eq, PartialOrd, Ord, Clone, Copy)]
enum Prec {
    Arrow,      // lowest: `a -> b`
    Union,      // `a | b`
    _Intersect, // `a & b` (unused for now — no NixOS types produce intersections)
    _Atom,      // highest: primitives, parens, lists, attrsets
}

/// Collect all leaf (non-Union) members from a possibly nested union tree.
fn flatten_union(members: &[NixosTypeInfo]) -> Vec<&NixosTypeInfo> {
    fn flatten_one(ty: &NixosTypeInfo) -> Vec<&NixosTypeInfo> {
        match ty {
            NixosTypeInfo::Union { members } => members.iter().flat_map(flatten_one).collect(),
            // NullOr is sugar for `elem | null` — count the inner elem and a
            // null-carrier so the heuristic sees all the leaf types.
            NixosTypeInfo::NullOr { elem } => {
                let mut leaves = flatten_one(elem);
                leaves.push(ty);
                leaves
            }
            other => vec![other],
        }
    }
    members.iter().flat_map(flatten_one).collect()
}

/// Detect "freeform value" unions produced by NixOS format types
/// (pkgs.formats.json/yaml/toml). These are oneOf unions that list every
/// possible Nix value kind: bool, int, float, string, path, attrsOf, listOf,
/// null. Expanding them into a tix union causes false type errors on field
/// access (e.g. `config.services.blocky.settings.ports` fails because `path`
/// can't have fields). Collapse them to `any` instead: their values can be
/// any of those kinds.
///
/// Heuristic: a union is freeform if its flattened leaves (>= 4) include
/// at least one `path` primitive, one `List`, and one `AttrsOf`/`Anything`.
fn is_freeform_value_union(members: &[NixosTypeInfo]) -> bool {
    // At low extraction depth, freeform format types (json/yaml/toml) collapse
    // to a union of Anything members. Detect this and treat as freeform.
    if !members.is_empty() && members.iter().all(|m| matches!(m, NixosTypeInfo::Anything)) {
        return true;
    }
    let leaves = flatten_union(members);
    if leaves.len() < 4 {
        return false;
    }
    let has_path = leaves
        .iter()
        .any(|m| matches!(m, NixosTypeInfo::Primitive { value } if value == "path"));
    let has_list = leaves
        .iter()
        .any(|m| matches!(m, NixosTypeInfo::List { .. }));
    let has_attrs = leaves
        .iter()
        .any(|m| matches!(m, NixosTypeInfo::AttrsOf { .. } | NixosTypeInfo::Anything));
    has_path && has_list && has_attrs
}

/// Check if a type is "set-like" — submodule, attrsOf, or freeform union.
/// These types almost always have non-null defaults (`{}`) when a default
/// is declared, making it safe to strip `| null` from their `nullOr` wrapper.
/// Freeform value unions (from `pkgs.formats.json/yaml/toml`) are included
/// because they represent flexible attrsets that always default to `{}`.
/// At low extraction depth, freeform unions collapse to `Union [Anything, ...]`
/// — we detect this by checking if all members are `Anything`.
/// Note: standalone `Anything` is excluded because it's ambiguous at the
/// `nullOr` level — with the depth-preserving `nullOr` extraction, primitives
/// are always correctly extracted, so `Anything` inside `NullOr` only appears
/// for genuinely complex types.
fn is_set_like(ty: &NixosTypeInfo) -> bool {
    match ty {
        NixosTypeInfo::Submodule { .. }
        | NixosTypeInfo::SubmoduleRef { .. }
        | NixosTypeInfo::AttrsOf { .. } => true,
        NixosTypeInfo::Union { members } => {
            is_freeform_value_union(members)
                || (!members.is_empty()
                    && members.iter().all(|m| matches!(m, NixosTypeInfo::Anything)))
        }
        _ => false,
    }
}

/// Alias names of submodule records, by key.
type AliasNames = std::collections::BTreeMap<String, String>;

/// Convert a NixOS type to a .tix type expression string.
const STRING: &str = "string";

/// Options holding code, by path (`*` is any one segment), and the
/// `Embedded` alias from the built-in stubs they're typed as. A path
/// matches at its end: a shared submodule record has the path of its first
/// use (`boot.initrd.systemd.services.<name>`, also `systemd.services`'s).
/// Zsh options are `Bash`: close enough to highlight.
const CODE_OPTIONS: &[(&[&str], &str)] = &[
    // NixOS
    (&["systemd", "services", "*", "script"], "Bash"),
    (&["systemd", "services", "*", "preStart"], "Bash"),
    (&["systemd", "services", "*", "postStart"], "Bash"),
    (&["systemd", "services", "*", "preStop"], "Bash"),
    (&["systemd", "services", "*", "postStop"], "Bash"),
    (&["systemd", "services", "*", "reload"], "Bash"),
    (&["systemd", "user", "services", "*", "script"], "Bash"),
    (&["systemd", "user", "services", "*", "preStart"], "Bash"),
    (&["systemd", "user", "services", "*", "postStart"], "Bash"),
    (&["systemd", "user", "services", "*", "preStop"], "Bash"),
    (&["systemd", "user", "services", "*", "postStop"], "Bash"),
    (&["systemd", "user", "services", "*", "reload"], "Bash"),
    (&["environment", "shellInit"], "Bash"),
    (&["environment", "loginShellInit"], "Bash"),
    (&["environment", "interactiveShellInit"], "Bash"),
    (&["programs", "bash", "shellInit"], "Bash"),
    (&["programs", "bash", "loginShellInit"], "Bash"),
    (&["programs", "bash", "interactiveShellInit"], "Bash"),
    (&["programs", "bash", "promptInit"], "Bash"),
    (&["programs", "zsh", "shellInit"], "Bash"),
    (&["programs", "zsh", "loginShellInit"], "Bash"),
    (&["programs", "zsh", "interactiveShellInit"], "Bash"),
    (&["programs", "zsh", "promptInit"], "Bash"),
    (&["programs", "fish", "shellInit"], "Fish"),
    (&["programs", "fish", "loginShellInit"], "Fish"),
    (&["programs", "fish", "interactiveShellInit"], "Fish"),
    (&["programs", "fish", "promptInit"], "Fish"),
    (&["boot", "initrd", "preDeviceCommands"], "Bash"),
    (&["boot", "initrd", "postDeviceCommands"], "Bash"),
    (&["boot", "initrd", "preLVMCommands"], "Bash"),
    (&["boot", "initrd", "postMountCommands"], "Bash"),
    (&["boot", "initrd", "preFailCommands"], "Bash"),
    (&["boot", "initrd", "postResumeCommands"], "Bash"),
    (&["boot", "initrd", "extraUtilsCommands"], "Bash"),
    (&["boot", "initrd", "extraUtilsCommandsTest"], "Bash"),
    (&["networking", "firewall", "extraCommands"], "Bash"),
    (&["networking", "firewall", "extraStopCommands"], "Bash"),
    (&["powerManagement", "powerUpCommands"], "Bash"),
    (&["powerManagement", "powerDownCommands"], "Bash"),
    (&["powerManagement", "resumeCommands"], "Bash"),
    (
        &["services", "xserver", "displayManager", "sessionCommands"],
        "Bash",
    ),
    (
        &["services", "xserver", "displayManager", "setupCommands"],
        "Bash",
    ),
    (&["system", "activationScripts", "*"], "Bash"),
    (&["system", "activationScripts", "*", "text"], "Bash"),
    (&["system", "userActivationScripts", "*"], "Bash"),
    (&["system", "userActivationScripts", "*", "text"], "Bash"),
    // Home Manager
    (&["programs", "bash", "initExtra"], "Bash"),
    (&["programs", "bash", "profileExtra"], "Bash"),
    (&["programs", "bash", "bashrcExtra"], "Bash"),
    (&["programs", "bash", "logoutExtra"], "Bash"),
    (&["programs", "zsh", "initContent"], "Bash"),
    (&["programs", "zsh", "initExtra"], "Bash"),
    (&["programs", "zsh", "initExtraFirst"], "Bash"),
    (&["programs", "zsh", "initExtraBeforeCompInit"], "Bash"),
    (&["programs", "zsh", "envExtra"], "Bash"),
    (&["programs", "zsh", "profileExtra"], "Bash"),
    (&["programs", "zsh", "loginExtra"], "Bash"),
    (&["programs", "zsh", "logoutExtra"], "Bash"),
    (&["programs", "fish", "shellInitLast"], "Fish"),
    (&["programs", "fish", "functions", "*"], "Fish"),
    (&["programs", "fish", "functions", "*", "body"], "Fish"),
    (&["programs", "neovim", "extraLuaConfig"], "Lua"),
    (&["programs", "neovim", "initLua"], "Lua"),
    (&["programs", "wezterm", "extraConfig"], "Lua"),
];

/// The `Embedded` alias for the string option at `path`, if it holds code.
fn code_option_lang(path: &[String]) -> Option<&'static str> {
    CODE_OPTIONS.iter().find_map(|(pattern, alias)| {
        let tail = path
            .len()
            .checked_sub(pattern.len())
            .map(|start| &path[start..]);
        let matches = tail.is_some_and(|tail| {
            pattern
                .iter()
                .zip(tail)
                .all(|(p, seg)| *p == "*" || p == seg)
        });
        matches.then_some(*alias)
    })
}

pub fn type_to_tix(ty: &NixosTypeInfo) -> String {
    type_to_tix_in(ty, &AliasNames::new(), &[])
}

/// `ty`, the type of the option at `path`.
fn type_to_tix_in(ty: &NixosTypeInfo, names: &AliasNames, path: &[String]) -> String {
    type_to_tix_prec(ty, Prec::Arrow, names, path)
}

fn type_to_tix_prec(ty: &NixosTypeInfo, ctx: Prec, names: &AliasNames, path: &[String]) -> String {
    let elem_path = |seg: &str| {
        let mut p = path.to_vec();
        p.push(seg.to_string());
        p
    };
    match ty {
        // `types.path` holds strings too (its check accepts any absolute
        // string-like value); derivations are left out.
        NixosTypeInfo::Primitive { value } if value == "path" => {
            let result = "path | string".to_string();
            if ctx > Prec::Union {
                format!("({})", result)
            } else {
                result
            }
        }

        NixosTypeInfo::Primitive { value } if value == STRING => {
            code_option_lang(path).unwrap_or(STRING).to_string()
        }

        NixosTypeInfo::Primitive { value } => value.clone(),

        // Packages are derivations — the Derivation type alias is always
        // available from the built-in lib.tix stubs.
        NixosTypeInfo::Package => "Derivation".to_string(),

        NixosTypeInfo::List { elem } => {
            format!(
                "[{}]",
                type_to_tix_prec(elem, Prec::Arrow, names, &elem_path("*"))
            )
        }

        NixosTypeInfo::AttrsOf { elem } => {
            format!(
                "{{ _: {} }}",
                type_to_tix_prec(elem, Prec::Arrow, names, &elem_path("<name>"))
            )
        }

        NixosTypeInfo::NullOr { elem } => {
            let inner = type_to_tix_prec(elem, Prec::Union, names, path);
            let result = format!("{} | null", inner);
            if ctx > Prec::Union {
                format!("({})", result)
            } else {
                result
            }
        }

        NixosTypeInfo::Union { members } => {
            if members.is_empty() || is_freeform_value_union(members) {
                "any".to_string()
            } else {
                // `path` renders as `path | string`: split it so a `str`
                // member doesn't repeat `string`.
                let mut parts: Vec<String> = Vec::new();
                for m in members {
                    let part = type_to_tix_prec(m, Prec::Union, names, path);
                    let split = match m {
                        NixosTypeInfo::Primitive { value } if value == "path" => {
                            part.split(" | ").map(str::to_string).collect()
                        }
                        _ => vec![part],
                    };
                    for part in split {
                        if !parts.contains(&part) {
                            parts.push(part);
                        }
                    }
                }
                let result = parts.join(" | ");
                if ctx > Prec::Union {
                    format!("({})", result)
                } else {
                    result
                }
            }
        }

        // TODO: use literal types when supported (e.g. `"enabled" | "disabled"`)
        NixosTypeInfo::Enum => "string".to_string(),

        NixosTypeInfo::Submodule { options } => {
            options_to_attrset_ty_inner(options, 0, false, &[], names, path)
        }

        // An unknown key (no record) is still an attrset.
        NixosTypeInfo::SubmoduleRef { key } => names
            .get(key)
            .cloned()
            .unwrap_or_else(|| "{ ... }".to_string()),

        NixosTypeInfo::Function { result } => {
            let res = type_to_tix_prec(result, Prec::Arrow, names, path);
            let result_str = format!("{{ ... }} -> {}", res);
            if ctx > Prec::Arrow {
                format!("({})", result_str)
            } else {
                result_str
            }
        }

        NixosTypeInfo::Anything => "any".to_string(),
    }
}

// =============================================================================
// Option Tree → Attrset Type
// =============================================================================
//
// Walks the option tree and produces a .tix attrset type string with proper
// indentation. Namespaces become nested open attrsets, options become typed
// fields.

/// Convert an option tree (BTreeMap from the JSON) to a .tix attrset type string.
/// When `emit_docs` is true, option descriptions are emitted as `##` doc comments.
pub fn options_to_attrset_ty(
    options: &std::collections::BTreeMap<String, OptionNode>,
    indent: usize,
) -> String {
    options_to_attrset_ty_inner(options, indent, false, &[], &AliasNames::new(), &[])
}

/// Like `options_to_attrset_ty` but with doc comment emission control and
/// optional `@source` annotation emission.
pub fn options_to_attrset_ty_with_docs(
    options: &std::collections::BTreeMap<String, OptionNode>,
    indent: usize,
    full_descriptions: bool,
    source_roots: &[(String, PathBuf)],
) -> String {
    options_to_attrset_ty_inner(
        options,
        indent,
        full_descriptions,
        source_roots,
        &AliasNames::new(),
        &[],
    )
}

fn options_to_attrset_ty_inner(
    options: &std::collections::BTreeMap<String, OptionNode>,
    indent: usize,
    emit_docs: bool,
    source_roots: &[(String, PathBuf)],
    names: &AliasNames,
    path: &[String],
) -> String {
    if options.is_empty() {
        return "{ ... }".to_string();
    }

    let pad = "  ".repeat(indent + 1);
    let close_pad = "  ".repeat(indent);
    let mut fields = Vec::new();

    for (name, node) in options {
        let field_name = lang_ty::field_name(name);
        let mut path = path.to_vec();
        path.push(name.clone());
        match node {
            OptionNode::Option(leaf) => {
                // Heuristic: for `nullOr` wrapping a set-like inner type
                // (submodule, attrsOf, anything) with a default declared,
                // the default is almost always non-null (`{}`), so we strip
                // `| null` to avoid false positives on field access.
                // Primitive nullOr types (bool, string, etc.) commonly default
                // to null, so we keep `| null` for those.
                let ty_str = if leaf.has_default {
                    match &leaf.type_info {
                        NixosTypeInfo::NullOr { elem } if is_set_like(elem) => {
                            type_to_tix_in(elem, names, &path)
                        }
                        other => type_to_tix_in(other, names, &path),
                    }
                } else {
                    type_to_tix_in(&leaf.type_info, names, &path)
                };
                let mut line_parts: Vec<String> = Vec::new();

                // Grammar: named_field = { doc_block? ~ source_annotation? ~ field_name ~ ... }
                // Doc comments must come before @source.

                // Emit doc comment if we have a description.
                if emit_docs {
                    if let Some(ref desc) = leaf.description {
                        let doc_text = format_description(desc);
                        for doc_line in doc_text.lines() {
                            if doc_line.is_empty() {
                                line_parts.push(format!("{}##", pad));
                            } else {
                                line_parts.push(format!("{}## {}", pad, doc_line));
                            }
                        }
                    }
                }

                // Emit @source annotation if position is available.
                maybe_emit_source(leaf.pos.as_ref(), source_roots, &pad, &mut line_parts);

                line_parts.push(format!("{}{}: {}", pad, field_name, ty_str));
                fields.push(line_parts.join("\n"));
            }
            OptionNode::Namespace(ns) => {
                let nested = options_to_attrset_ty_inner(
                    &ns.children,
                    indent + 1,
                    emit_docs,
                    source_roots,
                    names,
                    &path,
                );
                let mut line_parts: Vec<String> = Vec::new();
                maybe_emit_source(ns.pos.as_ref(), source_roots, &pad, &mut line_parts);
                line_parts.push(format!("{}{}: {}", pad, field_name, nested));
                fields.push(line_parts.join("\n"));
            }
        }
    }

    // Open attrset (with `...`) since NixOS modules can extend config freely.
    format!("{{\n{},\n{}...\n{}}}", fields.join(",\n"), pad, close_pad,)
}

/// Format a description for emission as `##` doc comment lines.
/// By default, uses only the first paragraph (up to the first blank line).
fn format_description(desc: &str) -> String {
    // Take the first paragraph only — NixOS descriptions often have lengthy
    // multi-paragraph explanations that are too verbose for inline docs.
    let trimmed = desc.trim();
    match trimmed.find("\n\n") {
        Some(idx) => trimmed[..idx].to_string(),
        None => trimmed.to_string(),
    }
}

// =============================================================================
// .tix File Generation
// =============================================================================

/// The kind of stub file being generated, controlling the type alias name
/// and the context val declarations included in the output.
pub enum StubKind {
    Nixos,
    HomeManager,
    /// A user-defined module system — e.g. `flake-parts`, `devenv`. The
    /// options tree produces a `<Name>Config` type alias, and the supplied
    /// context-arg list becomes the emitted `val` declarations.
    Custom {
        /// System name in kebab-case (e.g. `"flake-parts"`). Used for
        /// filenames, header text, and as the basis of `type_name`.
        name: String,
        /// Module arg names to emit as `val` declarations. The first arg
        /// gets typed as `<Name>Config`; others get known mappings
        /// (`lib` → `Lib`, `pkgs` → `Pkgs`) or `{ ... }` as a fallback.
        context_args: Vec<String>,
    },
}

impl StubKind {
    /// Construct a [`StubKind::Custom`] with a kebab-case name.
    pub fn custom(name: impl Into<String>, context_args: Vec<String>) -> Self {
        StubKind::Custom {
            name: name.into(),
            context_args,
        }
    }

    fn type_name(&self) -> String {
        match self {
            StubKind::Nixos => "NixosConfig".into(),
            StubKind::HomeManager => "HomeManagerConfig".into(),
            StubKind::Custom { name, .. } => format!("{}Config", pascal_case(name)),
        }
    }

    fn label(&self) -> String {
        match self {
            StubKind::Nixos => "NixOS".into(),
            StubKind::HomeManager => "Home Manager".into(),
            StubKind::Custom { name, .. } => name.clone(),
        }
    }

    fn command(&self) -> String {
        match self {
            StubKind::Nixos => "tix stubs generate nixos".into(),
            StubKind::HomeManager => "tix stubs generate home-manager".into(),
            StubKind::Custom { name, .. } => {
                format!("tix stubs generate module --name {name}")
            }
        }
    }

    fn context_key(&self) -> String {
        match self {
            StubKind::Nixos => "nixos".into(),
            StubKind::HomeManager => "home".into(),
            StubKind::Custom { name, .. } => name.clone(),
        }
    }

    fn example_glob(&self) -> &'static str {
        match self {
            StubKind::Nixos => "modules/**/*.nix",
            StubKind::HomeManager => "home/**/*.nix",
            StubKind::Custom { .. } => "modules/**/*.nix",
        }
    }

    fn context_vals(&self) -> String {
        match self {
            // NixOS module arguments: { config, lib, pkgs, options, modulesPath, ... }
            // `options` is the option *declaration* tree, not the evaluated config.
            // Each leaf is an option descriptor, not the final value — use `{ ... }`
            // rather than NixosConfig to avoid false type errors on `options.*.default`.
            StubKind::Nixos => "val config :: NixosConfig;\n\
                 val lib :: Lib;\n\
                 val pkgs :: Pkgs;\n\
                 val options :: { ... };\n\
                 val modulesPath :: path;\n"
                .into(),
            // Home Manager module arguments: { config, lib, pkgs, options, osConfig, ... }
            StubKind::HomeManager => "val config :: HomeManagerConfig;\n\
                 val lib :: Lib;\n\
                 val pkgs :: Pkgs;\n\
                 val options :: { ... };\n\
                 val osConfig :: { ... };\n"
                .into(),
            StubKind::Custom { context_args, .. } => {
                let type_name = self.type_name();
                context_args
                    .iter()
                    .map(|arg| format!("val {arg} :: {};\n", arg_type(arg, &type_name)))
                    .collect()
            }
        }
    }
}

/// Map a module-arg name to its emitted type. `config` is the conventional
/// name for the options tree, so it gets the system's `<Name>Config` type;
/// other known names map to their canonical aliases. Unknown names fall
/// through to an open attrset, which users can override precisely by
/// layering a hand-written `.tix` after the generated stub in
/// `[context.*].stubs` (later entries win on name collisions).
fn arg_type(arg: &str, system_type: &str) -> String {
    match arg {
        "config" => system_type.into(),
        "lib" => "Lib".into(),
        "pkgs" => "Pkgs".into(),
        _ => "{ ... }".into(),
    }
}

/// Convert a kebab-case (or snake_case) identifier to PascalCase.
/// `"flake-parts"` → `"FlakeParts"`, `"devenv"` → `"Devenv"`.
fn pascal_case(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    let mut capitalize_next = true;
    for c in s.chars() {
        if c == '-' || c == '_' {
            capitalize_next = true;
        } else if capitalize_next {
            out.extend(c.to_uppercase());
            capitalize_next = false;
        } else {
            out.push(c);
        }
    }
    out
}

/// Name each submodule record's alias after the option path of its first use,
/// prefixed by the system (`HomeManagerAccountsCalendarAccounts`). The root
/// key names the config type itself. Collisions get a numeric suffix, in key
/// order.
fn alias_names(tree: &OptionTree, kind: &StubKind) -> AliasNames {
    let type_name = kind.type_name();
    let prefix = type_name.strip_suffix("Config").unwrap_or(&type_name);
    let mut taken = std::collections::BTreeSet::from([type_name.clone()]);
    let mut names = AliasNames::new();

    for (key, record) in &tree.submodules {
        if Some(key) == tree.root_key.as_ref() {
            names.insert(key.clone(), type_name.clone());
            continue;
        }
        // Optionless submodules (freeform or empty) are all `{ ... }`.
        if record.options.is_empty() {
            names.insert(key.clone(), "{ ... }".to_string());
            continue;
        }
        let base = format!("{prefix}{}", path_pascal_case(&record.path));
        let name = (1..)
            .map(|n| {
                if n == 1 {
                    base.clone()
                } else {
                    format!("{base}{n}")
                }
            })
            .find(|name| !taken.contains(name))
            .unwrap();
        taken.insert(name.clone());
        names.insert(key.clone(), name);
    }
    if let Some(root) = &tree.root_key {
        names.insert(root.clone(), type_name);
    }
    names
}

/// `["accounts", "calendar", "<name>", "remote"]` → `AccountsCalendarRemote`:
/// placeholders dropped, non-alphanumerics split words.
fn path_pascal_case(path: &[String]) -> String {
    path.iter()
        .filter(|seg| *seg != "<name>" && *seg != "*")
        .flat_map(|seg| seg.split(|c: char| !c.is_ascii_alphanumeric()))
        .filter(|word| !word.is_empty())
        .map(|word| {
            let mut chars = word.chars();
            let first = chars.next().unwrap().to_ascii_uppercase();
            std::iter::once(first).chain(chars).collect::<String>()
        })
        .collect()
}

/// Generate a complete .tix file string from an option tree.
///
/// The output includes:
///   - A type alias (`NixosConfig` or `HomeManagerConfig`)
///   - Context val declarations (`config`, `lib`, `pkgs`, etc.) so the file
///     can serve as a drop-in replacement for the `@nixos` or `@home-manager`
///     built-in context stubs with real typed config.
///
/// When `full_descriptions` is true, option descriptions are emitted as `##`
/// doc comment lines above each field.
#[cfg(test)]
pub fn generate_tix_file(
    options: &std::collections::BTreeMap<String, OptionNode>,
    kind: &StubKind,
) -> String {
    generate_tix_file_with_docs(&OptionTree::plain(options.clone()), kind, false, &[])
}

/// Like `generate_tix_file` but with explicit doc comment control.
pub fn generate_tix_file_with_docs(
    tree: &OptionTree,
    kind: &StubKind,
    full_descriptions: bool,
    source_roots: &[(String, PathBuf)],
) -> String {
    let type_name = kind.type_name();
    let names = alias_names(tree, kind);
    let render = |options: &Options, path: &[String]| {
        options_to_attrset_ty_inner(options, 0, full_descriptions, source_roots, &names, path)
    };

    let attrset_ty = render(&tree.options, &[]);
    let mut records: Vec<_> = tree
        .submodules
        .iter()
        .filter(|(key, record)| Some(*key) != tree.root_key.as_ref() && !record.options.is_empty())
        .map(|(key, record)| (&names[key], record))
        .collect();
    records.sort_by_key(|(name, _)| *name);
    let records: String = records
        .into_iter()
        .map(|(name, record)| {
            format!(
                "type {name} = {};\n\n",
                render(&record.options, &record.path)
            )
        })
        .collect();
    let command = kind.command();
    let label = kind.label();
    let ctx = kind.context_key();
    let example_glob = kind.example_glob();
    let context_vals = kind.context_vals();

    format!(
        "# Auto-generated {label} option type stubs.\n\
         # Generated by: {command}\n\
         #\n\
         # Re-generate with: {command} -o <this-file>\n\
         #\n\
         # Use in tix.toml as a context stub to get typed config:\n\
         #\n\
         #   [context.{ctx}]\n\
         #   includes = [\"{example_glob}\"]\n\
         #   stubs = [\"./path/to/this-file.tix\"]\n\
         \n\
         type {type_name} = {attrset_ty};\n\
         \n\
         {records}\
         {context_vals}",
    )
}

// =============================================================================
// Nix Evaluation
// =============================================================================
//
// Shells out to `nix eval --json` with our extraction expression embedded.
// Supports two modes:
//   1. Nixpkgs mode: evaluate `(import <nixpkgs/nixos> {}).options`
//   2. Flake mode: evaluate a specific nixosConfiguration from a flake

/// Default for [`CommonOptions::max_depth`].
pub const DEFAULT_MAX_DEPTH: u32 = 8;

/// Shared options for all `gen-stubs` subcommands.
pub struct CommonOptions {
    pub nixpkgs: Option<PathBuf>,
    pub flake: Option<PathBuf>,
    /// Pre-computed option tree JSON. When set, skip `nix eval` and read from this file.
    pub from_json: Option<PathBuf>,
    pub output: Option<PathBuf>,
    pub max_depth: u32,
    /// Emit `##` doc comments with option descriptions.
    pub descriptions: bool,
    /// Source roots for `@source` annotations. Each entry maps a source id
    /// (e.g. "nixpkgs") to an absolute path. Absolute paths in `NixPosition.file`
    /// are stripped against these roots to produce relative `@source` annotations.
    pub source_roots: Vec<(String, PathBuf)>,
}

/// Options for the `gen-stubs nixos` subcommand.
pub struct NixosOptions {
    pub common: CommonOptions,
    pub hostname: Option<String>,
}

/// Options for the `gen-stubs home-manager` subcommand.
pub struct HomeManagerOptions {
    pub common: CommonOptions,
    /// Explicit path to a home-manager source tree (default: flake registry).
    pub home_manager: Option<PathBuf>,
    /// Username to select from `homeConfigurations` (required if flake has multiple).
    pub username: Option<String>,
}

/// Build the full nix expression that imports extract-options.nix and passes
/// the correct `options` argument.
fn build_nix_expr(opts: &NixosOptions) -> String {
    let extractor = include_str!("../../../tools/extract-options.nix");

    // Build the expression that produces the NixOS option tree.
    // `eval-config.nix` is used instead of `<nixpkgs/nixos>` because the latter
    // requires a `nixos-config` in NIX_PATH. eval-config.nix with an empty module
    // list gives us the full NixOS option tree without needing a system configuration.
    let options_expr = if let Some(ref flake_path) = opts.common.flake {
        let flake = flake_path.display();
        if let Some(ref host) = opts.hostname {
            format!("(builtins.getFlake \"{flake}\").nixosConfigurations.\"{host}\".options")
        } else {
            // Try the sole configuration, or fall back to "default".
            format!(
                "let flake = builtins.getFlake \"{flake}\"; \
                 hosts = builtins.attrNames flake.nixosConfigurations; \
                 name = if builtins.length hosts == 1 then builtins.head hosts \
                        else \"default\"; \
                 in flake.nixosConfigurations.${{name}}.options"
            )
        }
    } else {
        let nixpkgs = match opts.common.nixpkgs {
            Some(ref p) => format!("{}", p.display()),
            None => "<nixpkgs>".to_string(),
        };
        format!(
            "(import ({nixpkgs} + \"/nixos/lib/eval-config.nix\") {{ modules = [ {{ _module.check = false; }} ]; }}).options"
        )
    };

    format!(
        "let extract = {}; in extract {{ options = {}; maxDepth = {}; }}",
        extractor, options_expr, opts.common.max_depth,
    )
}

// =============================================================================
// Home Manager Nix Evaluation
// =============================================================================
//
// Home Manager evaluation is more complex than NixOS because:
//   1. HM extends `lib` with `lib.hm.*` helpers that modules depend on
//   2. HM modules need `pkgs` and `osConfig` as module arguments
//   3. The module list is loaded via `modules/modules.nix`, not eval-config.nix
//
// Supports three modes:
//   1. Registry mode (default): fetch HM from the flake registry
//   2. Explicit path: use a local home-manager source tree
//   3. Flake mode: extract options from a flake's homeConfigurations

/// Build the nix expression for evaluating Home Manager options.
fn build_hm_nix_expr(opts: &HomeManagerOptions) -> String {
    let extractor = include_str!("../../../tools/extract-options.nix");

    // Determine how to get the home-manager source.
    let hm_source = if let Some(ref flake_path) = opts.common.flake {
        let flake = flake_path.display();
        // In flake mode, get the options directly from a homeConfiguration.
        let options_expr = if let Some(ref user) = opts.username {
            format!("(builtins.getFlake \"{flake}\").homeConfigurations.\"{user}\".options")
        } else {
            format!(
                "let flake = builtins.getFlake \"{flake}\"; \
                 users = builtins.attrNames flake.homeConfigurations; \
                 name = if builtins.length users == 1 then builtins.head users \
                        else \"default\"; \
                 in flake.homeConfigurations.${{name}}.options"
            )
        };

        // Flake mode: options come directly from the evaluated configuration.
        return format!(
            "let extract = {}; in extract {{ options = {}; maxDepth = {}; }}",
            extractor, options_expr, opts.common.max_depth,
        );
    } else {
        // Non-flake mode: load HM from explicit path or registry.
        match opts.home_manager {
            Some(ref p) => format!("{}", p.display()),
            None => r#"builtins.getFlake "home-manager""#.to_string(),
        }
    };

    let nixpkgs = match opts.common.nixpkgs {
        Some(ref p) => format!("import {} {{}}", p.display()),
        None => "import <nixpkgs> {}".to_string(),
    };

    // Home Manager extends lib with `lib.hm.*` helpers that many modules
    // reference; its own extension makes HM's lib see the extended lib.
    // Same evaluation as nix/generate-stubs-runtime.nix.
    format!(
        r#"let
  extract = {extractor};
  pkgs = {nixpkgs};
  hmSrc = {hm_source};
  extendedLib = import (hmSrc + "/modules/lib/stdlib-extended.nix") pkgs.lib;
  hmModuleList = import (hmSrc + "/modules/modules.nix") {{
    inherit pkgs;
    lib = extendedLib;
    check = false;
  }};
  eval = extendedLib.evalModules {{
    modules = hmModuleList ++ [{{
      _module.check = false;
      _module.args = {{
        # Override HM's own `pkgs` (misc/nixpkgs.nix), which forces `home.stateVersion`.
        pkgs = extendedLib.mkForce pkgs;
        osConfig = {{}};
      }};
    }}];
  }};
in extract {{ options = eval.options; maxDepth = {max_depth}; }}"#,
        max_depth = opts.common.max_depth,
    )
}

/// Run `nix eval --json --impure --expr <expr>`, parse the JSON output into
/// an option tree. `label` is used in the progress message (e.g. "NixOS").
fn invoke_nix_eval_common(
    expr: &str,
    label: &str,
) -> Result<OptionTree, Box<dyn std::error::Error>> {
    let mut cmd = Command::new("nix");
    cmd.args(["eval", "--json", "--expr", expr]);
    cmd.arg("--impure");

    eprintln!("Evaluating {label} options (this may take a while)...");
    let output = cmd.output()?;

    if !output.status.success() {
        let stderr = String::from_utf8_lossy(&output.stderr);
        return Err(format!("nix eval failed:\n{}", stderr).into());
    }

    Ok(OptionTree::parse(&output.stdout)?)
}

/// Invoke `nix eval --json` for Home Manager and parse the result.
pub fn invoke_hm_nix_eval(
    opts: &HomeManagerOptions,
) -> Result<OptionTree, Box<dyn std::error::Error>> {
    invoke_nix_eval_common(&build_hm_nix_expr(opts), "Home Manager")
}

/// Invoke `nix eval --json` for NixOS and parse the result.
pub fn invoke_nix_eval(opts: &NixosOptions) -> Result<OptionTree, Box<dyn std::error::Error>> {
    invoke_nix_eval_common(&build_nix_expr(opts), "NixOS")
}

// =============================================================================
// Entry Point
// =============================================================================

/// Read a pre-computed option tree JSON file.
fn read_json_file(path: &std::path::Path) -> Result<OptionTree, Box<dyn std::error::Error>> {
    let data =
        std::fs::read(path).map_err(|e| format!("failed to read {}: {}", path.display(), e))?;
    let tree = OptionTree::parse(&data)
        .map_err(|e| format!("failed to parse JSON from {}: {}", path.display(), e))?;
    Ok(tree)
}

/// Run the `gen-stubs nixos` subcommand.
pub fn run_nixos(mut opts: NixosOptions) -> Result<(), Box<dyn std::error::Error>> {
    opts.common.nixpkgs =
        eval_source_or_root(&opts.common.nixpkgs, &opts.common.source_roots, "nixpkgs");
    let tree = match opts.common.from_json {
        Some(ref path) => read_json_file(path)?,
        None => invoke_nix_eval(&opts)?,
    };
    let tix_content = generate_tix_file_with_docs(
        &tree,
        &StubKind::Nixos,
        opts.common.descriptions,
        &opts.common.source_roots,
    );
    write_generated_stubs(
        &tix_content,
        opts.common.output.as_ref(),
        "NixOS",
        &opts.common.source_roots,
    )
}

/// Run the `gen-stubs home-manager` subcommand.
pub fn run_home_manager(mut opts: HomeManagerOptions) -> Result<(), Box<dyn std::error::Error>> {
    opts.common.nixpkgs =
        eval_source_or_root(&opts.common.nixpkgs, &opts.common.source_roots, "nixpkgs");
    opts.home_manager = eval_source_or_root(
        &opts.home_manager,
        &opts.common.source_roots,
        "home-manager",
    );
    let tree = match opts.common.from_json {
        Some(ref path) => read_json_file(path)?,
        None => invoke_hm_nix_eval(&opts)?,
    };
    let tix_content = generate_tix_file_with_docs(
        &tree,
        &StubKind::HomeManager,
        opts.common.descriptions,
        &opts.common.source_roots,
    );
    write_generated_stubs(
        &tix_content,
        opts.common.output.as_ref(),
        "Home Manager",
        &opts.common.source_roots,
    )
}

// =============================================================================
// Generic module-system generation
// =============================================================================

/// Options for the `stubs generate module` subcommand.
pub struct ModuleOptions {
    pub common: CommonOptions,
    /// System name (kebab-case) — used for filename, header text, and
    /// as the basis of the `<Name>Config` type alias.
    pub name: String,
    /// Nix expression producing an evalModules-style options tree.
    /// Ignored if `common.from_json` is set.
    pub options_expr: Option<String>,
    /// Context-arg names to emit as `val` declarations.
    pub context_args: Vec<String>,
}

/// Wrap the user's options expression in the generic `extract-options.nix`
/// helper, then run `nix eval --json` and return the parsed tree.
fn invoke_module_nix_eval(opts: &ModuleOptions) -> Result<OptionTree, Box<dyn std::error::Error>> {
    let options_expr = opts
        .options_expr
        .as_deref()
        .ok_or("--options-expr is required unless --from-json is given")?;
    let extractor = include_str!("../../../tools/extract-options.nix");
    let expr = format!(
        "let extract = {extractor}; in extract {{ options = ({options_expr}); maxDepth = {}; }}",
        opts.common.max_depth,
    );
    invoke_nix_eval_common(&expr, &opts.name)
}

/// Run the `stubs generate module` subcommand.
pub fn run_module(opts: ModuleOptions) -> Result<(), Box<dyn std::error::Error>> {
    let tree = match opts.common.from_json {
        Some(ref path) => read_json_file(path)?,
        None => invoke_module_nix_eval(&opts)?,
    };
    // Normalize empty → `["config"]` once here so CLI and LSP subprocess
    // callers can both pass `context_args` through unchanged.
    let context_args = if opts.context_args.is_empty() {
        vec!["config".to_string()]
    } else {
        opts.context_args.clone()
    };
    let kind = StubKind::custom(opts.name.clone(), context_args);
    let tix_content = generate_tix_file_with_docs(
        &tree,
        &kind,
        opts.common.descriptions,
        &opts.common.source_roots,
    );
    write_generated_stubs(
        &tix_content,
        opts.common.output.as_ref(),
        &opts.name,
        &opts.common.source_roots,
    )
}

// =============================================================================
// Pkgs Classification
// =============================================================================
//
// Classifies nixpkgs top-level attributes by evaluating them with nix and
// generating val declarations. Most attrs are derivations; the rest are
// attrsets (sub-package-sets) or functions.

/// Options for the `gen-stubs pkgs` subcommand.
pub struct PkgsOptions {
    pub nixpkgs: Option<PathBuf>,
    /// Pre-computed classification JSON. When set, skip `nix eval` and read from this file.
    pub from_json: Option<PathBuf>,
    pub output: Option<PathBuf>,
    /// Maximum depth for recursing into sub-package-sets (e.g. llvmPackages, python3Packages).
    /// 0 = flat (no recursion), 1 = one level deep (default).
    pub max_depth: u32,
    /// Source roots for `@source` annotations (same as `CommonOptions.source_roots`).
    pub source_roots: Vec<(String, PathBuf)>,
}

/// A classified nixpkgs attribute. The name is the map key (not stored here).
/// Non-derivation attrsets with `recurseForDerivations = true` get `children`
/// populated recursively up to the configured max depth.
#[derive(Debug, Deserialize)]
struct PkgClassification {
    #[serde(rename = "type")]
    nix_type: String,
    is_derivation: bool,
    #[serde(default)]
    children: Option<std::collections::BTreeMap<String, PkgClassification>>,
    /// When set, this package is an alias for another (e.g. `python3Packages`
    /// aliasing `python313Packages`). Detected via `dontRecurseIntoAttrs`
    /// + matching `builtins.attrNames`.
    #[serde(default)]
    alias_of: Option<String>,
    /// Callable attrset (has `__functor` attribute). Examples: `fetchurl`,
    /// `buildGoModule`, `mkShell`. `builtins.typeOf` returns `"set"` for these,
    /// but they behave as functions.
    #[serde(default)]
    has_functor: bool,
    /// For lambdas: parameter names and whether each has a default value.
    /// Extracted via `builtins.functionArgs`. `None` for non-lambdas or
    /// positional (non-attrset-pattern) lambdas.
    #[serde(default)]
    function_args: Option<std::collections::BTreeMap<String, bool>>,
    #[serde(default)]
    pos: Option<NixPosition>,
}

/// Recursive tree of classified nixpkgs attributes.
type PkgTree = std::collections::BTreeMap<String, PkgClassification>;

/// Build the nix expression that recursively classifies nixpkgs attributes.
///
/// For each attr, we try to evaluate it and record:
///   - `type`: result of `builtins.typeOf`
///   - `is_derivation`: whether `value.type == "derivation"` (the conventional derivation marker)
///   - `children`: (optional) recursed sub-package-set contents
///
/// Non-derivation attrsets with `recurseForDerivations = true` are recursed into
/// up to `max_depth` levels. This is the same mechanism `nix search`, `nix-env -qa`,
/// and Hydra use to discover packages inside sub-package-sets like `llvmPackages`
/// and `python3Packages`.
///
/// Attrs that fail `tryEval` (broken or platform-restricted packages) are skipped.
fn build_pkgs_classify_expr(nixpkgs: &Option<PathBuf>, max_depth: u32) -> String {
    let nixpkgs_path = match nixpkgs {
        Some(ref p) => format!("{}", p.display()),
        None => "<nixpkgs>".to_string(),
    };
    format!(
        r#"let
  pkgs = import {nixpkgs_path} {{}};
  classifySet = depth: attrset:
    builtins.listToAttrs (builtins.concatMap (name:
      let v = builtins.tryEval (builtins.getAttr name attrset);
      in if !v.success then []
      else let
        ty = builtins.typeOf v.value;
        isDrv = (builtins.tryEval ((v.value.type or null) == "derivation")).value or false;
        shouldRecurse = !isDrv && ty == "set" && depth > 0
          && ((builtins.tryEval (v.value.recurseForDerivations or false)).value or false);
        children = if shouldRecurse then classifySet (depth - 1) v.value else null;
        hasFunctor = !isDrv && ty == "set"
          && (builtins.tryEval (v.value ? __functor)).value or false;
        funcArgs = if ty == "lambda"
          then (builtins.tryEval (builtins.functionArgs v.value)).value or null
          else null;
      in [{{
        inherit name;
        value = {{ type = ty; is_derivation = isDrv; }}
          // (if hasFunctor then {{ has_functor = true; }} else {{}})
          // (if funcArgs != null then {{ function_args = funcArgs; }} else {{}})
          // (if children != null then {{ inherit children; }} else {{}});
      }}]
    ) (builtins.attrNames attrset));

  # Alias detection: for non-recursed attrsets where recurseForDerivations is
  # explicitly false (the dontRecurseIntoAttrs signature), find a recursed
  # sibling with identical attrNames. Only runs at the top level.
  #
  # Whole package sets (pkgs.pkgs, buildPackages, pkgsStatic, ...) alias
  # `pkgs` itself. Only top-level package sets carry both pkgsCross and stdenv.
  isPkgSet = v: (builtins.tryEval (v ? pkgsCross && v ? stdenv)).value or false;
  namesOf = s: builtins.filter (n: n != "recurseForDerivations") (builtins.attrNames s);

  detectAliases = tree: attrset:
    let
      recursedNames = builtins.filter (name:
        (tree.${{name}} or {{}}) ? children
      ) (builtins.attrNames tree);
    in builtins.mapAttrs (name: entry:
      if entry ? children || entry ? alias_of
         || entry.is_derivation || entry.type != "set" then entry
      else let
        val = builtins.tryEval (builtins.getAttr name attrset);
        hasExplicitFalse = val.success
          && val.value ? recurseForDerivations
          && val.value.recurseForDerivations == false;
      in if val.success && isPkgSet val.value then entry // {{ alias_of = "pkgs"; }}
      else if !hasExplicitFalse then entry
      else let
        candNames = namesOf val.value;
        match = builtins.filter (rName:
          namesOf (builtins.getAttr rName attrset) == candNames
        ) recursedNames;
      in if match == [] then entry
         else entry // {{ alias_of = builtins.head match; }}
    ) tree;

in detectAliases (classifySet {max_depth} pkgs) pkgs"#,
    )
}

/// Invoke `nix eval --json` to classify nixpkgs attributes recursively.
fn invoke_pkgs_classify(
    nixpkgs: &Option<PathBuf>,
    max_depth: u32,
) -> Result<PkgTree, Box<dyn std::error::Error>> {
    let expr = build_pkgs_classify_expr(nixpkgs, max_depth);
    let mut cmd = Command::new("nix");
    cmd.args(["eval", "--json", "--expr", &expr]);
    cmd.arg("--impure");

    eprintln!("Classifying nixpkgs attributes (max depth {max_depth}, this may take a while)...");
    let output = cmd.output()?;

    if !output.status.success() {
        let stderr = String::from_utf8_lossy(&output.stderr);
        return Err(format!("nix eval failed:\n{}", stderr).into());
    }

    let tree: PkgTree = serde_json::from_slice(&output.stdout)?;
    Ok(tree)
}

/// Accumulates classification statistics during .tix emission.
#[derive(Default)]
struct PkgsStats {
    derivations: usize,
    attrsets: usize,
    functions: usize,
    functors: usize,
    sub_package_sets: usize,
    aliases: usize,
    noise_skipped: usize,
    curated_skipped: usize,
}

/// Capitalize a name for use as a type alias reference (first char uppercase,
/// rest unchanged). Module names like `python313Packages` become `Python313Packages`.
fn capitalize(name: &str) -> String {
    let mut chars = name.chars();
    match chars.next() {
        None => String::new(),
        Some(c) => c.to_uppercase().to_string() + chars.as_str(),
    }
}

/// Generate a .tix file from a recursive tree of classified nixpkgs attributes.
///
/// Classification rules:
///   - `type == "set" && is_derivation` → `val name :: Derivation;`
///   - `type == "set" && !is_derivation` with children → `module name { ... }` (nested sub-package-set)
///   - `type == "set" && !is_derivation` without children → `val name :: { ... };` (opaque attrset)
///   - `type == "lambda"` → `val name :: a -> b;` (generic function, args unknowable without evaluation)
///   - Other types (string, list, etc.) → skip (rare, not useful as context args)
fn generate_pkgs_tix(tree: &PkgTree, source_roots: &[(String, PathBuf)]) -> String {
    let mut lines = vec![
        "# Auto-generated nixpkgs attribute stubs.".to_string(),
        "# Generated by: tix gen-stubs pkgs".to_string(),
        "#".to_string(),
        "# Re-generate with: tix gen-stubs pkgs -o <this-file>".to_string(),
        "#".to_string(),
        "# Load via --stubs to extend the built-in Pkgs type alias with all".to_string(),
        "# nixpkgs attributes. The module merges with the hand-curated".to_string(),
        "# `module pkgs` in the built-in stubs, so @callpackage picks these up".to_string(),
        "# automatically.".to_string(),
        String::new(),
        "module pkgs {".to_string(),
    ];

    let mut stats = PkgsStats::default();
    emit_pkg_tree(tree, 1, &mut lines, &mut stats, source_roots);

    lines.push("}".to_string());

    eprintln!(
        "Classified {} attributes: {} derivations, {} attrsets, {} functors, {} functions, {} sub-package-sets, {} aliases ({} noise skipped, {} curated skipped)",
        stats.derivations + stats.attrsets + stats.functors + stats.functions + stats.sub_package_sets + stats.aliases,
        stats.derivations,
        stats.attrsets,
        stats.functors,
        stats.functions,
        stats.sub_package_sets,
        stats.aliases,
        stats.noise_skipped,
        stats.curated_skipped,
    );

    lines.push(String::new()); // trailing newline
    lines.join("\n")
}

/// Infrastructure noise attrs that appear on many packages but provide no
/// useful type information. Skipped during emission.
const NOISE_ATTRS: &[&str] = &[
    "override",
    "overrideDerivation",
    "overrideScope",
    "overrideScope'",
    "newScope",
    "recurseForDerivations",
];

/// Top-level names that have hand-curated types in `stubs/lib.tix` (inside
/// `module pkgs { ... }`). We skip these in generated output so the curated
/// types aren't shadowed by less accurate generated ones.
const CURATED_TOP_LEVEL: &[&str] = &[
    "stdenv",
    "mkDerivation",
    "mkShell",
    "mkShellNoCC",
    "fetchurl",
    "fetchFromGitHub",
    "fetchFromGitLab",
    "fetchgit",
    "fetchzip",
    "fetchpatch",
    "fetchpatch2",
    "callPackage",
    "callPackages",
    "writeShellScript",
    "writeShellScriptBin",
    "writers",
    "testers",
    "writeText",
    "writeShellApplication",
    "symlinkJoin",
    "runCommand",
    "runCommandCC",
    "runCommandLocal",
    "lib",
];

/// Recursively emit val/module declarations for a package tree at the given
/// indentation level. Names that cannot be valid bare identifiers are emitted
/// as `val "quoted.name" :: ...;` rather than modules.
fn emit_pkg_tree(
    tree: &PkgTree,
    indent: usize,
    lines: &mut Vec<String>,
    stats: &mut PkgsStats,
    source_roots: &[(String, PathBuf)],
) {
    let pad = "  ".repeat(indent);

    for (name, pkg) in tree {
        // `val` declarations require bare identifiers — the .tix grammar
        // doesn't support quoted names in val/module position. Skip names
        // that contain characters like `+`, `.`, etc.
        if needs_quoting(name) {
            continue;
        }

        // Skip infrastructure noise attrs that add no type information.
        if NOISE_ATTRS.contains(&name.as_str()) {
            stats.noise_skipped += 1;
            continue;
        }

        // At the top level of `module pkgs` (indent == 1), skip names that
        // have hand-curated types in stubs/lib.tix to avoid shadowing them.
        if indent == 1 && CURATED_TOP_LEVEL.contains(&name.as_str()) {
            stats.curated_skipped += 1;
            continue;
        }

        // Alias reference: emit `val name :: AliasTarget;` where AliasTarget
        // is the capitalized module name (e.g. Python313Packages).
        if let Some(ref target) = pkg.alias_of {
            let alias_type = capitalize(target);
            stats.aliases += 1;
            maybe_emit_source(pkg.pos.as_ref(), source_roots, &pad, lines);
            lines.push(format!("{pad}val {name} :: {alias_type};"));
            continue;
        }

        match (pkg.nix_type.as_str(), pkg.is_derivation) {
            ("set", true) => {
                stats.derivations += 1;
                maybe_emit_source(pkg.pos.as_ref(), source_roots, &pad, lines);
                lines.push(format!("{pad}val {name} :: Derivation;"));
            }
            ("set", false) => {
                // Sub-package-sets with children become nested modules.
                if let Some(ref children) = pkg.children {
                    if !children.is_empty() {
                        stats.sub_package_sets += 1;
                        maybe_emit_source(pkg.pos.as_ref(), source_roots, &pad, lines);
                        lines.push(format!("{pad}module {name} {{"));
                        emit_pkg_tree(children, indent + 1, lines, stats, source_roots);
                        lines.push(format!("{pad}}}"));
                        continue;
                    }
                }

                // Callable attrsets with __functor: emit the functor signature
                // so the type checker recognizes these as callable.
                if pkg.has_functor {
                    stats.functors += 1;
                    maybe_emit_source(pkg.pos.as_ref(), source_roots, &pad, lines);
                    lines.push(format!(
                        "{pad}val {name} :: {{ __functor: a -> b -> c, ... }};"
                    ));
                    continue;
                }

                stats.attrsets += 1;
                maybe_emit_source(pkg.pos.as_ref(), source_roots, &pad, lines);
                lines.push(format!("{pad}val {name} :: {{ ... }};"));
            }
            ("lambda", _) => {
                stats.functions += 1;
                maybe_emit_source(pkg.pos.as_ref(), source_roots, &pad, lines);
                // When functionArgs is available (attrset-pattern lambda), emit
                // a typed parameter set instead of the generic `a -> b`.
                if let Some(ref args) = pkg.function_args {
                    if !args.is_empty() {
                        let params = emit_function_args(args);
                        lines.push(format!("{pad}val {name} :: {{ {params}, ... }} -> a;"));
                        continue;
                    }
                }
                lines.push(format!("{pad}val {name} :: a -> b;"));
            }
            _ => continue,
        }
    }
}

/// Format function parameter names from `builtins.functionArgs` into a .tix
/// attrset pattern. Each param gets a unique generic type variable. Params
/// with defaults get the `?` optional marker (e.g. `src?: b`).
fn emit_function_args(args: &std::collections::BTreeMap<String, bool>) -> String {
    // Generate fresh type variable names: a, b, c, ... z, a1, b1, ...
    let var_names = (0..).map(|i| {
        let letter = (b'a' + (i % 26) as u8) as char;
        if i < 26 {
            letter.to_string()
        } else {
            format!("{}{}", letter, i / 26)
        }
    });

    args.iter()
        .zip(var_names)
        .map(|((param, &has_default), var)| {
            if has_default {
                format!("{param}?: {var}")
            } else {
                format!("{param}: {var}")
            }
        })
        .collect::<Vec<_>>()
        .join(", ")
}

/// Run the `gen-stubs pkgs` subcommand.
pub fn run_pkgs(mut opts: PkgsOptions) -> Result<(), Box<dyn std::error::Error>> {
    opts.nixpkgs = eval_source_or_root(&opts.nixpkgs, &opts.source_roots, "nixpkgs");
    let tree: PkgTree = match opts.from_json {
        Some(ref path) => {
            let data = std::fs::read(path)
                .map_err(|e| format!("failed to read {}: {}", path.display(), e))?;
            serde_json::from_slice(&data)
                .map_err(|e| format!("failed to parse JSON from {}: {}", path.display(), e))?
        }
        None => invoke_pkgs_classify(&opts.nixpkgs, opts.max_depth)?,
    };
    let tix_content = generate_pkgs_tix(&tree, &opts.source_roots);
    write_generated_stubs(
        &tix_content,
        opts.output.as_ref(),
        "pkgs",
        &opts.source_roots,
    )
}

/// Validate and write generated .tix content to a file or stdout.
fn write_generated_stubs(
    tix_content: &str,
    output: Option<&PathBuf>,
    label: &str,
    source_roots: &[(String, PathBuf)],
) -> Result<(), Box<dyn std::error::Error>> {
    // Validate the generated .tix output parses correctly.
    if let Err(e) = comment_parser::parse_tix_file(tix_content) {
        eprintln!(
            "Warning: generated .tix file has parse errors (please report this bug): {}",
            e
        );
    }

    match output {
        Some(path) => {
            // Ensure parent directory exists.
            if let Some(parent) = path.parent() {
                std::fs::create_dir_all(parent)?;
            }
            std::fs::write(path, tix_content)?;
            eprintln!("Wrote {} option stubs to {}", label, path.display());

            if !source_roots.is_empty() && !tix_content.contains("@source ") {
                eprintln!(
                    "Warning: --source-root given but no @source annotations were emitted. \
                     Option positions did not match any source root — is the evaluated \
                     source tree the same as the --source-root path?"
                );
            }

            // Record the source roots next to the stubs so consumers of the
            // directory (TIX_BUILTIN_STUBS) can resolve `@source` annotations
            // without re-running generation.
            if !source_roots.is_empty() {
                if let Some(parent) = path.parent() {
                    merge_source_roots_file(parent, source_roots)?;
                }
            }
        }
        None => {
            std::io::stdout().write_all(tix_content.as_bytes())?;
        }
    }

    Ok(())
}

/// Merge `source_roots` into `<dir>/source-roots.txt` (`id=path` per line),
/// preserving entries from earlier generator runs into the same directory
/// (e.g. nixos.tix and home-manager.tix are generated separately).
fn merge_source_roots_file(
    dir: &Path,
    source_roots: &[(String, PathBuf)],
) -> Result<(), Box<dyn std::error::Error>> {
    let path = dir.join(lang_check::aliases::SOURCE_ROOTS_FILE);
    let mut entries: std::collections::BTreeMap<String, String> = std::collections::BTreeMap::new();

    if let Ok(existing) = std::fs::read_to_string(&path) {
        for line in existing.lines() {
            let line = line.trim();
            if line.is_empty() || line.starts_with('#') {
                continue;
            }
            if let Some((id, root)) = line.split_once('=') {
                entries.insert(id.trim().to_string(), root.trim().to_string());
            }
        }
    }
    for (id, root) in source_roots {
        entries.insert(id.clone(), root.display().to_string());
    }

    let mut contents = String::from("# Source roots for @source annotations. Generated by tix.\n");
    for (id, root) in &entries {
        contents.push_str(&format!("{id}={root}\n"));
    }
    std::fs::write(&path, contents)?;
    Ok(())
}

// =============================================================================
// Tests
// =============================================================================

#[cfg(test)]
mod tests {
    use super::*;
    use std::collections::BTreeMap;

    #[test]
    fn source_roots_file_merges_across_runs() {
        let dir = tempfile::tempdir().unwrap();
        merge_source_roots_file(
            dir.path(),
            &[("nixpkgs".to_string(), PathBuf::from("/nix/store/aaa"))],
        )
        .unwrap();
        // Second generator run (e.g. home-manager.tix) adds a root and
        // updates an existing one.
        merge_source_roots_file(
            dir.path(),
            &[
                ("nixpkgs".to_string(), PathBuf::from("/nix/store/bbb")),
                ("home-manager".to_string(), PathBuf::from("/nix/store/hm")),
            ],
        )
        .unwrap();

        let contents =
            std::fs::read_to_string(dir.path().join(lang_check::aliases::SOURCE_ROOTS_FILE))
                .unwrap();
        assert!(contents.contains("nixpkgs=/nix/store/bbb"), "{contents}");
        assert!(
            contents.contains("home-manager=/nix/store/hm"),
            "{contents}"
        );
        assert!(!contents.contains("/nix/store/aaa"), "{contents}");
    }

    // -------------------------------------------------------------------------
    // StubKind::Custom
    // -------------------------------------------------------------------------

    fn simple_options_tree() -> BTreeMap<String, OptionNode> {
        let mut tree = BTreeMap::new();
        tree.insert(
            "foo".to_string(),
            OptionNode::Option(OptionLeaf {
                _is_option: true,
                type_info: NixosTypeInfo::Primitive {
                    value: "string".into(),
                },
                description: None,
                has_default: false,
                pos: None,
            }),
        );
        tree
    }

    #[test]
    fn custom_stub_kind_uses_pascal_case_type_name() {
        let kind = StubKind::custom("flake-parts", vec!["config".into()]);
        assert_eq!(kind.type_name(), "FlakePartsConfig");
    }

    #[test]
    fn custom_stub_kind_single_word_name() {
        let kind = StubKind::custom("devenv", vec!["config".into()]);
        assert_eq!(kind.type_name(), "DevenvConfig");
    }

    #[test]
    fn custom_stub_kind_maps_by_name() {
        // `config` gets the options-tree type regardless of position;
        // unknown names (self, inputs, withSystem) get the opaque attrset.
        let kind = StubKind::custom(
            "flake-parts",
            vec![
                "self".into(),
                "inputs".into(),
                "config".into(),
                "withSystem".into(),
            ],
        );
        let vals = kind.context_vals();
        assert!(
            vals.contains("val config :: FlakePartsConfig"),
            "got: {vals}"
        );
        assert!(vals.contains("val self :: { ... }"), "got: {vals}");
        assert!(vals.contains("val inputs :: { ... }"), "got: {vals}");
        assert!(vals.contains("val withSystem :: { ... }"), "got: {vals}");
    }

    #[test]
    fn custom_stub_kind_reorder_is_order_independent() {
        // Reordering the list must not change the emitted types — the
        // type of each arg is determined by its name, not its position.
        let ordering_a =
            StubKind::custom("mysys", vec!["config".into(), "lib".into(), "pkgs".into()])
                .context_vals();
        let ordering_b =
            StubKind::custom("mysys", vec!["pkgs".into(), "config".into(), "lib".into()])
                .context_vals();
        let ordering_c =
            StubKind::custom("mysys", vec!["lib".into(), "pkgs".into(), "config".into()])
                .context_vals();
        let extract = |vals: &str| -> std::collections::BTreeSet<String> {
            vals.lines().map(|l| l.trim().to_string()).collect()
        };
        assert_eq!(extract(&ordering_a), extract(&ordering_b));
        assert_eq!(extract(&ordering_a), extract(&ordering_c));
        // Sanity: `config` maps to the system type in every ordering.
        assert!(ordering_a.contains("val config :: MysysConfig"));
        assert!(ordering_b.contains("val config :: MysysConfig"));
        assert!(ordering_c.contains("val config :: MysysConfig"));
    }

    #[test]
    fn custom_stub_kind_emits_known_arg_types() {
        let kind = StubKind::custom("mysys", vec!["config".into(), "lib".into(), "pkgs".into()]);
        let vals = kind.context_vals();
        assert!(vals.contains("val config :: MysysConfig"), "got: {vals}");
        assert!(vals.contains("val lib :: Lib"), "got: {vals}");
        assert!(vals.contains("val pkgs :: Pkgs"), "got: {vals}");
    }

    #[test]
    fn custom_stub_kind_generates_valid_tix_file() {
        let tree = simple_options_tree();
        let kind = StubKind::custom("flake-parts", vec!["config".into(), "inputs".into()]);
        let content = generate_tix_file_with_docs(&OptionTree::plain(tree), &kind, false, &[]);
        // Must parse as a valid .tix file.
        comment_parser::parse_tix_file(&content)
            .unwrap_or_else(|e| panic!("generated .tix failed to parse:\n{content}\n\nError: {e}"));
        // Should reference the custom system name in the file header and
        // the type alias.
        assert!(content.contains("FlakePartsConfig"));
        // Custom systems always use the generic placeholder glob.
        assert!(content.contains("modules/**/*.nix"));
    }

    // -------------------------------------------------------------------------
    // JSON deserialization
    // -------------------------------------------------------------------------

    #[test]
    fn deserialize_primitive_option() {
        let json = r#"{"_isOption": true, "typeInfo": {"type": "primitive", "value": "bool"}}"#;
        let node: OptionNode = serde_json::from_str(json).unwrap();
        match node {
            OptionNode::Option(leaf) => {
                assert!(leaf._is_option);
                assert_eq!(
                    leaf.type_info,
                    NixosTypeInfo::Primitive {
                        value: "bool".into()
                    }
                );
            }
            _ => panic!("expected Option"),
        }
    }

    #[test]
    fn deserialize_namespace() {
        let json = r#"{
            "_isOption": false,
            "children": {
                "enable": {"_isOption": true, "typeInfo": {"type": "primitive", "value": "bool"}}
            }
        }"#;
        let node: OptionNode = serde_json::from_str(json).unwrap();
        match node {
            OptionNode::Namespace(ns) => {
                assert!(!ns._is_option);
                assert!(ns.children.contains_key("enable"));
            }
            _ => panic!("expected Namespace"),
        }
    }

    #[test]
    fn deserialize_list_type() {
        let json = r#"{"type": "list", "elem": {"type": "primitive", "value": "string"}}"#;
        let ty: NixosTypeInfo = serde_json::from_str(json).unwrap();
        assert_eq!(
            ty,
            NixosTypeInfo::List {
                elem: Box::new(NixosTypeInfo::Primitive {
                    value: "string".into()
                })
            }
        );
    }

    #[test]
    fn deserialize_attrs_of() {
        let json = r#"{"type": "attrsOf", "elem": {"type": "primitive", "value": "int"}}"#;
        let ty: NixosTypeInfo = serde_json::from_str(json).unwrap();
        assert_eq!(
            ty,
            NixosTypeInfo::AttrsOf {
                elem: Box::new(NixosTypeInfo::Primitive {
                    value: "int".into()
                })
            }
        );
    }

    #[test]
    fn deserialize_null_or() {
        let json = r#"{"type": "nullOr", "elem": {"type": "primitive", "value": "string"}}"#;
        let ty: NixosTypeInfo = serde_json::from_str(json).unwrap();
        assert_eq!(
            ty,
            NixosTypeInfo::NullOr {
                elem: Box::new(NixosTypeInfo::Primitive {
                    value: "string".into()
                })
            }
        );
    }

    #[test]
    fn deserialize_union() {
        let json = r#"{"type": "union", "members": [
            {"type": "primitive", "value": "string"},
            {"type": "primitive", "value": "int"}
        ]}"#;
        let ty: NixosTypeInfo = serde_json::from_str(json).unwrap();
        match ty {
            NixosTypeInfo::Union { members } => assert_eq!(members.len(), 2),
            _ => panic!("expected Union"),
        }
    }

    #[test]
    fn deserialize_submodule() {
        let json = r#"{"type": "submodule", "options": {
            "port": {"_isOption": true, "typeInfo": {"type": "primitive", "value": "int"}}
        }}"#;
        let ty: NixosTypeInfo = serde_json::from_str(json).unwrap();
        match ty {
            NixosTypeInfo::Submodule { options } => {
                assert!(options.contains_key("port"));
            }
            _ => panic!("expected Submodule"),
        }
    }

    #[test]
    fn deserialize_function() {
        let json = r#"{"type": "function", "result": {"type": "primitive", "value": "bool"}}"#;
        let ty: NixosTypeInfo = serde_json::from_str(json).unwrap();
        assert_eq!(
            ty,
            NixosTypeInfo::Function {
                result: Box::new(NixosTypeInfo::Primitive {
                    value: "bool".into()
                })
            }
        );
    }

    #[test]
    fn deserialize_enum_and_anything() {
        let _: NixosTypeInfo = serde_json::from_str(r#"{"type": "enum"}"#).unwrap();
        let _: NixosTypeInfo = serde_json::from_str(r#"{"type": "anything"}"#).unwrap();
        let _: NixosTypeInfo = serde_json::from_str(r#"{"type": "package"}"#).unwrap();
    }

    // -------------------------------------------------------------------------
    // type_to_tix conversion
    // -------------------------------------------------------------------------

    #[test]
    fn tix_primitives() {
        assert_eq!(
            type_to_tix(&NixosTypeInfo::Primitive {
                value: "bool".into()
            }),
            "bool"
        );
        assert_eq!(
            type_to_tix(&NixosTypeInfo::Primitive {
                value: "string".into()
            }),
            "string"
        );
        assert_eq!(
            type_to_tix(&NixosTypeInfo::Primitive {
                value: "int".into()
            }),
            "int"
        );
        assert_eq!(
            type_to_tix(&NixosTypeInfo::Primitive {
                value: "float".into()
            }),
            "float"
        );
        assert_eq!(
            type_to_tix(&NixosTypeInfo::Primitive {
                value: "path".into()
            }),
            "path | string"
        );
    }

    #[test]
    fn tix_union_with_path_and_string_dedups() {
        let ty = NixosTypeInfo::Union {
            members: vec![
                NixosTypeInfo::Primitive {
                    value: "string".into(),
                },
                NixosTypeInfo::Primitive {
                    value: "path".into(),
                },
            ],
        };
        assert_eq!(type_to_tix(&ty), "string | path");
    }

    #[test]
    fn tix_path_parenthesized_in_nullor() {
        let path = || {
            Box::new(NixosTypeInfo::Primitive {
                value: "path".into(),
            })
        };
        assert_eq!(
            type_to_tix(&NixosTypeInfo::NullOr { elem: path() }),
            "path | string | null"
        );
        assert_eq!(
            type_to_tix(&NixosTypeInfo::List { elem: path() }),
            "[path | string]"
        );
    }

    #[test]
    fn tix_list() {
        let ty = NixosTypeInfo::List {
            elem: Box::new(NixosTypeInfo::Primitive {
                value: "string".into(),
            }),
        };
        assert_eq!(type_to_tix(&ty), "[string]");
    }

    #[test]
    fn tix_attrs_of() {
        let ty = NixosTypeInfo::AttrsOf {
            elem: Box::new(NixosTypeInfo::Primitive {
                value: "int".into(),
            }),
        };
        assert_eq!(type_to_tix(&ty), "{ _: int }");
    }

    #[test]
    fn tix_null_or() {
        let ty = NixosTypeInfo::NullOr {
            elem: Box::new(NixosTypeInfo::Primitive {
                value: "string".into(),
            }),
        };
        assert_eq!(type_to_tix(&ty), "string | null");
    }

    #[test]
    fn tix_null_or_parenthesization() {
        // nullOr (listOf string) inside a list — the `[...]` brackets already
        // delimit, so no extra parens needed around the inner union.
        let inner = NixosTypeInfo::NullOr {
            elem: Box::new(NixosTypeInfo::List {
                elem: Box::new(NixosTypeInfo::Primitive {
                    value: "string".into(),
                }),
            }),
        };
        let outer = NixosTypeInfo::List {
            elem: Box::new(inner),
        };
        assert_eq!(type_to_tix(&outer), "[[string] | null]");
    }

    #[test]
    fn tix_null_or_in_arrow_needs_parens() {
        // `nullOr string -> bool` should not parenthesize since -> binds tighter
        // than |. But `(nullOr string) -> bool` as a *param* needs parens.
        // Test: nullOr as the *result* of functionTo — no parens needed.
        let ty = NixosTypeInfo::Function {
            result: Box::new(NixosTypeInfo::NullOr {
                elem: Box::new(NixosTypeInfo::Primitive {
                    value: "string".into(),
                }),
            }),
        };
        assert_eq!(type_to_tix(&ty), "{ ... } -> string | null");
    }

    #[test]
    fn tix_union() {
        let ty = NixosTypeInfo::Union {
            members: vec![
                NixosTypeInfo::Primitive {
                    value: "string".into(),
                },
                NixosTypeInfo::Primitive {
                    value: "int".into(),
                },
            ],
        };
        assert_eq!(type_to_tix(&ty), "string | int");
    }

    #[test]
    fn tix_enum() {
        assert_eq!(type_to_tix(&NixosTypeInfo::Enum), "string");
    }

    #[test]
    fn tix_package() {
        assert_eq!(type_to_tix(&NixosTypeInfo::Package), "Derivation");
    }

    /// Unknown types (and untyped placeholders of removed options) may be
    /// anything, not just attrsets.
    #[test]
    fn tix_anything() {
        assert_eq!(type_to_tix(&NixosTypeInfo::Anything), "any");
    }

    /// NixOS format types (pkgs.formats.json/yaml/toml) produce oneOf unions
    /// containing path, list, attrsOf, null, and various primitives. These
    /// represent "any valid JSON/YAML/TOML value" and should collapse to
    /// `{ ... }` so that field access doesn't produce false type errors.
    #[test]
    fn tix_freeform_value_union_collapses() {
        // Mimics the expanded type of `pkgs.formats.json {}.type`:
        //   oneOf [bool int float str path (attrsOf valueType) (listOf valueType) null]
        let ty = NixosTypeInfo::Union {
            members: vec![
                NixosTypeInfo::Primitive {
                    value: "bool".into(),
                },
                NixosTypeInfo::Union {
                    members: vec![
                        NixosTypeInfo::Primitive {
                            value: "int".into(),
                        },
                        NixosTypeInfo::Union {
                            members: vec![
                                NixosTypeInfo::Primitive {
                                    value: "float".into(),
                                },
                                NixosTypeInfo::Union {
                                    members: vec![
                                        NixosTypeInfo::Primitive {
                                            value: "string".into(),
                                        },
                                        NixosTypeInfo::Union {
                                            members: vec![
                                                NixosTypeInfo::Primitive {
                                                    value: "path".into(),
                                                },
                                                NixosTypeInfo::Union {
                                                    members: vec![
                                                        NixosTypeInfo::AttrsOf {
                                                            elem: Box::new(NixosTypeInfo::Anything),
                                                        },
                                                        NixosTypeInfo::Union {
                                                            members: vec![
                                                                NixosTypeInfo::List {
                                                                    elem: Box::new(
                                                                        NixosTypeInfo::Anything,
                                                                    ),
                                                                },
                                                                NixosTypeInfo::NullOr {
                                                                    elem: Box::new(
                                                                        NixosTypeInfo::Anything,
                                                                    ),
                                                                },
                                                            ],
                                                        },
                                                    ],
                                                },
                                            ],
                                        },
                                    ],
                                },
                            ],
                        },
                    ],
                },
            ],
        };
        assert_eq!(type_to_tix(&ty), "any");
    }

    /// A normal union like `string | int` should NOT be collapsed.
    #[test]
    fn tix_normal_union_preserved() {
        let ty = NixosTypeInfo::Union {
            members: vec![
                NixosTypeInfo::Primitive {
                    value: "string".into(),
                },
                NixosTypeInfo::Primitive {
                    value: "int".into(),
                },
            ],
        };
        assert_eq!(type_to_tix(&ty), "string | int");
    }

    /// `either path attrs` (2 members) should NOT be collapsed — it's a
    /// deliberate union, not a freeform value type.
    #[test]
    fn tix_path_or_attrs_preserved() {
        let ty = NixosTypeInfo::Union {
            members: vec![
                NixosTypeInfo::Primitive {
                    value: "path".into(),
                },
                NixosTypeInfo::AttrsOf {
                    elem: Box::new(NixosTypeInfo::Primitive {
                        value: "string".into(),
                    }),
                },
            ],
        };
        assert_eq!(type_to_tix(&ty), "path | string | { _: string }");
    }

    #[test]
    fn tix_function() {
        let ty = NixosTypeInfo::Function {
            result: Box::new(NixosTypeInfo::Primitive {
                value: "bool".into(),
            }),
        };
        assert_eq!(type_to_tix(&ty), "{ ... } -> bool");
    }

    #[test]
    fn tix_submodule() {
        let mut opts = BTreeMap::new();
        opts.insert(
            "enable".to_string(),
            OptionNode::Option(OptionLeaf {
                _is_option: true,
                type_info: NixosTypeInfo::Primitive {
                    value: "bool".into(),
                },
                description: None,
                has_default: false,
                pos: None,
            }),
        );
        let ty = NixosTypeInfo::Submodule { options: opts };
        let result = type_to_tix(&ty);
        assert!(result.contains("enable: bool"));
        assert!(result.contains("..."));
    }

    // -------------------------------------------------------------------------
    // options_to_attrset_ty
    // -------------------------------------------------------------------------

    #[test]
    fn empty_options() {
        let opts = BTreeMap::new();
        assert_eq!(options_to_attrset_ty(&opts, 0), "{ ... }");
    }

    #[test]
    fn flat_options() {
        let mut opts = BTreeMap::new();
        opts.insert(
            "enable".to_string(),
            OptionNode::Option(OptionLeaf {
                _is_option: true,
                type_info: NixosTypeInfo::Primitive {
                    value: "bool".into(),
                },
                description: None,
                has_default: false,
                pos: None,
            }),
        );
        opts.insert(
            "port".to_string(),
            OptionNode::Option(OptionLeaf {
                _is_option: true,
                type_info: NixosTypeInfo::Primitive {
                    value: "int".into(),
                },
                description: None,
                has_default: false,
                pos: None,
            }),
        );
        let result = options_to_attrset_ty(&opts, 0);
        assert!(result.contains("enable: bool"));
        assert!(result.contains("port: int"));
        assert!(result.contains("..."));
    }

    #[test]
    fn nested_namespace() {
        let mut inner = BTreeMap::new();
        inner.insert(
            "enable".to_string(),
            OptionNode::Option(OptionLeaf {
                _is_option: true,
                type_info: NixosTypeInfo::Primitive {
                    value: "bool".into(),
                },
                description: None,
                has_default: false,
                pos: None,
            }),
        );
        let mut outer = BTreeMap::new();
        outer.insert(
            "services".to_string(),
            OptionNode::Namespace(NamespaceNode {
                _is_option: false,
                children: inner,
                pos: None,
            }),
        );
        let result = options_to_attrset_ty(&outer, 0);
        assert!(result.contains("services:"));
        assert!(result.contains("enable: bool"));
    }

    #[test]
    fn source_annotation_on_option_field() {
        let mut opts = BTreeMap::new();
        opts.insert(
            "enable".to_string(),
            OptionNode::Option(OptionLeaf {
                _is_option: true,
                type_info: NixosTypeInfo::Primitive {
                    value: "bool".into(),
                },
                description: Some("Enable the service.".into()),
                has_default: false,
                pos: Some(NixPosition {
                    file: "/nix/store/abc-nixpkgs/nixos/modules/foo.nix".into(),
                    line: 42,
                    column: 5,
                }),
            }),
        );
        let roots = vec![(
            "nixpkgs".to_string(),
            PathBuf::from("/nix/store/abc-nixpkgs"),
        )];
        let result = options_to_attrset_ty_with_docs(&opts, 0, true, &roots);
        assert!(
            result.contains("@source nixpkgs:nixos/modules/foo.nix:42:5"),
            "expected @source annotation, got:\n{result}"
        );
        // Grammar: doc_block? ~ source_annotation? ~ field_name
        // Doc comments come before @source.
        let source_pos = result.find("@source").unwrap();
        let doc_pos = result.find("##").unwrap();
        assert!(doc_pos < source_pos, "doc comment should precede @source");
    }

    #[test]
    fn source_annotation_on_namespace() {
        let mut inner = BTreeMap::new();
        inner.insert(
            "enable".to_string(),
            OptionNode::Option(OptionLeaf {
                _is_option: true,
                type_info: NixosTypeInfo::Primitive {
                    value: "bool".into(),
                },
                description: None,
                has_default: false,
                pos: None,
            }),
        );
        let mut outer = BTreeMap::new();
        outer.insert(
            "services".to_string(),
            OptionNode::Namespace(NamespaceNode {
                _is_option: false,
                children: inner,
                pos: Some(NixPosition {
                    file: "/nix/store/abc-nixpkgs/nixos/modules/svc.nix".into(),
                    line: 10,
                    column: 3,
                }),
            }),
        );
        let roots = vec![(
            "nixpkgs".to_string(),
            PathBuf::from("/nix/store/abc-nixpkgs"),
        )];
        let result = options_to_attrset_ty_with_docs(&outer, 0, true, &roots);
        assert!(
            result.contains("@source nixpkgs:nixos/modules/svc.nix:10:3"),
            "expected @source annotation on namespace, got:\n{result}"
        );
    }

    // -------------------------------------------------------------------------
    // Round-trip: generate → parse
    // -------------------------------------------------------------------------

    #[test]
    fn round_trip_generated_tix_parses() {
        let mut services = BTreeMap::new();
        let mut openssh = BTreeMap::new();
        openssh.insert(
            "enable".to_string(),
            OptionNode::Option(OptionLeaf {
                _is_option: true,
                type_info: NixosTypeInfo::Primitive {
                    value: "bool".into(),
                },
                description: None,
                has_default: false,
                pos: None,
            }),
        );
        openssh.insert(
            "ports".to_string(),
            OptionNode::Option(OptionLeaf {
                _is_option: true,
                type_info: NixosTypeInfo::List {
                    elem: Box::new(NixosTypeInfo::Primitive {
                        value: "int".into(),
                    }),
                },
                description: None,
                has_default: false,
                pos: None,
            }),
        );
        services.insert(
            "openssh".to_string(),
            OptionNode::Namespace(NamespaceNode {
                _is_option: false,
                children: openssh,
                pos: None,
            }),
        );

        let mut tree = BTreeMap::new();
        tree.insert(
            "services".to_string(),
            OptionNode::Namespace(NamespaceNode {
                _is_option: false,
                children: services,
                pos: None,
            }),
        );
        tree.insert(
            "networking".to_string(),
            OptionNode::Namespace(NamespaceNode {
                _is_option: false,
                children: {
                    let mut m = BTreeMap::new();
                    m.insert(
                        "hostName".to_string(),
                        OptionNode::Option(OptionLeaf {
                            _is_option: true,
                            type_info: NixosTypeInfo::Primitive {
                                value: "string".into(),
                            },
                            description: None,
                            has_default: false,
                            pos: None,
                        }),
                    );
                    m.insert(
                        "firewall".to_string(),
                        OptionNode::Namespace(NamespaceNode {
                            _is_option: false,
                            children: {
                                let mut fw = BTreeMap::new();
                                fw.insert(
                                    "enable".to_string(),
                                    OptionNode::Option(OptionLeaf {
                                        _is_option: true,
                                        type_info: NixosTypeInfo::Primitive {
                                            value: "bool".into(),
                                        },
                                        description: None,
                                        has_default: false,
                                        pos: None,
                                    }),
                                );
                                fw.insert(
                                    "allowedTCPPorts".to_string(),
                                    OptionNode::Option(OptionLeaf {
                                        _is_option: true,
                                        type_info: NixosTypeInfo::List {
                                            elem: Box::new(NixosTypeInfo::Primitive {
                                                value: "int".into(),
                                            }),
                                        },
                                        description: None,
                                        has_default: false,
                                        pos: None,
                                    }),
                                );
                                fw
                            },
                            pos: None,
                        }),
                    );
                    m
                },
                pos: None,
            }),
        );

        let tix_content = generate_tix_file(&tree, &StubKind::Nixos);

        // The generated file must parse successfully.
        comment_parser::parse_tix_file(&tix_content).unwrap_or_else(|e| {
            panic!(
                "Generated .tix failed to parse:\n{}\n\nError: {}",
                tix_content, e
            );
        });
    }

    #[test]
    fn round_trip_with_complex_types() {
        let mut tree = BTreeMap::new();
        tree.insert(
            "nullableStr".to_string(),
            OptionNode::Option(OptionLeaf {
                _is_option: true,
                type_info: NixosTypeInfo::NullOr {
                    elem: Box::new(NixosTypeInfo::Primitive {
                        value: "string".into(),
                    }),
                },
                description: None,
                has_default: false,
                pos: None,
            }),
        );
        tree.insert(
            "packages".to_string(),
            OptionNode::Option(OptionLeaf {
                _is_option: true,
                type_info: NixosTypeInfo::List {
                    elem: Box::new(NixosTypeInfo::Package),
                },
                description: None,
                has_default: false,
                pos: None,
            }),
        );
        tree.insert(
            "extraConfig".to_string(),
            OptionNode::Option(OptionLeaf {
                _is_option: true,
                type_info: NixosTypeInfo::AttrsOf {
                    elem: Box::new(NixosTypeInfo::Primitive {
                        value: "string".into(),
                    }),
                },
                description: None,
                has_default: false,
                pos: None,
            }),
        );

        let tix_content = generate_tix_file(&tree, &StubKind::Nixos);
        comment_parser::parse_tix_file(&tix_content).unwrap_or_else(|e| {
            panic!(
                "Generated .tix failed to parse:\n{}\n\nError: {}",
                tix_content, e
            );
        });
    }

    // -------------------------------------------------------------------------
    // nullOr + default: strip | null for set-like inner types
    // -------------------------------------------------------------------------

    #[test]
    fn nullor_set_like_with_default_strips_null() {
        // nullOr (submodule {...}) with has_default: true → strip | null
        let mut tree = BTreeMap::new();
        tree.insert(
            "configuration".to_string(),
            OptionNode::Option(OptionLeaf {
                _is_option: true,
                type_info: NixosTypeInfo::NullOr {
                    elem: Box::new(NixosTypeInfo::Submodule {
                        options: {
                            let mut m = BTreeMap::new();
                            m.insert(
                                "server".to_string(),
                                OptionNode::Option(OptionLeaf {
                                    _is_option: true,
                                    type_info: NixosTypeInfo::Primitive {
                                        value: "string".into(),
                                    },
                                    description: None,
                                    has_default: false,
                                    pos: None,
                                }),
                            );
                            m
                        },
                    }),
                },
                description: None,
                has_default: true,
                pos: None,
            }),
        );

        let attrset = options_to_attrset_ty(&tree, 0);
        assert!(
            !attrset.contains("| null"),
            "Expected no `| null` for nullOr submodule with default:\n{attrset}"
        );
        assert!(
            attrset.contains("server: string"),
            "Expected inner submodule fields to be rendered:\n{attrset}"
        );
    }

    #[test]
    fn nullor_primitive_with_default_keeps_null() {
        // nullOr string with has_default: true → keep | null
        // (primitive nullOr options commonly default to null)
        let mut tree = BTreeMap::new();
        tree.insert(
            "setting".to_string(),
            OptionNode::Option(OptionLeaf {
                _is_option: true,
                type_info: NixosTypeInfo::NullOr {
                    elem: Box::new(NixosTypeInfo::Primitive {
                        value: "string".into(),
                    }),
                },
                description: None,
                has_default: true,
                pos: None,
            }),
        );

        let attrset = options_to_attrset_ty(&tree, 0);
        assert!(
            attrset.contains("string | null"),
            "Expected `| null` for nullOr primitive even with default:\n{attrset}"
        );
    }

    #[test]
    fn nullor_without_default_keeps_null() {
        // nullOr (submodule) without default → keep | null
        let mut tree = BTreeMap::new();
        tree.insert(
            "configuration".to_string(),
            OptionNode::Option(OptionLeaf {
                _is_option: true,
                type_info: NixosTypeInfo::NullOr {
                    elem: Box::new(NixosTypeInfo::Anything),
                },
                description: None,
                has_default: false,
                pos: None,
            }),
        );

        let attrset = options_to_attrset_ty(&tree, 0);
        assert!(
            attrset.contains("| null"),
            "Expected `| null` for nullOr anything without default:\n{attrset}"
        );
    }

    #[test]
    fn nullor_anything_with_default_keeps_null() {
        // nullOr (anything) with default → keep | null
        // Anything is a depth-limit fallback, could be any type.
        let mut tree = BTreeMap::new();
        tree.insert(
            "settings".to_string(),
            OptionNode::Option(OptionLeaf {
                _is_option: true,
                type_info: NixosTypeInfo::NullOr {
                    elem: Box::new(NixosTypeInfo::Anything),
                },
                description: None,
                has_default: true,
                pos: None,
            }),
        );

        let attrset = options_to_attrset_ty(&tree, 0);
        assert!(
            attrset.contains("| null"),
            "Expected `| null` for nullOr anything (depth-limit fallback):\n{attrset}"
        );
    }

    #[test]
    fn nullor_attrs_of_with_default_strips_null() {
        // nullOr (attrsOf string) with default → strip | null
        let mut tree = BTreeMap::new();
        tree.insert(
            "settings".to_string(),
            OptionNode::Option(OptionLeaf {
                _is_option: true,
                type_info: NixosTypeInfo::NullOr {
                    elem: Box::new(NixosTypeInfo::AttrsOf {
                        elem: Box::new(NixosTypeInfo::Primitive {
                            value: "string".into(),
                        }),
                    }),
                },
                description: None,
                has_default: true,
                pos: None,
            }),
        );

        let attrset = options_to_attrset_ty(&tree, 0);
        assert!(
            !attrset.contains("| null"),
            "Expected no `| null` for nullOr attrsOf with default:\n{attrset}"
        );
    }

    #[test]
    fn deserialize_has_default() {
        let json = r#"{
            "_isOption": true,
            "typeInfo": {"type": "nullOr", "elem": {"type": "primitive", "value": "string"}},
            "hasDefault": true
        }"#;
        let leaf: OptionLeaf = serde_json::from_str(json).unwrap();
        assert!(leaf.has_default);

        // Without the field — should default to false.
        let json_no_default = r#"{
            "_isOption": true,
            "typeInfo": {"type": "nullOr", "elem": {"type": "primitive", "value": "string"}}
        }"#;
        let leaf2: OptionLeaf = serde_json::from_str(json_no_default).unwrap();
        assert!(!leaf2.has_default);
    }

    #[test]
    fn round_trip_with_hyphenated_names() {
        let mut tree = BTreeMap::new();
        let mut boot = BTreeMap::new();
        boot.insert(
            "systemd-boot".to_string(),
            OptionNode::Namespace(NamespaceNode {
                _is_option: false,
                children: {
                    let mut m = BTreeMap::new();
                    m.insert(
                        "enable".to_string(),
                        OptionNode::Option(OptionLeaf {
                            _is_option: true,
                            type_info: NixosTypeInfo::Primitive {
                                value: "bool".into(),
                            },
                            description: None,
                            has_default: false,
                            pos: None,
                        }),
                    );
                    m
                },
                pos: None,
            }),
        );
        tree.insert(
            "boot".to_string(),
            OptionNode::Namespace(NamespaceNode {
                _is_option: false,
                children: boot,
                pos: None,
            }),
        );

        let tix_content = generate_tix_file(&tree, &StubKind::Nixos);
        assert!(tix_content.contains("systemd-boot"));
        comment_parser::parse_tix_file(&tix_content).unwrap_or_else(|e| {
            panic!(
                "Generated .tix with hyphens failed to parse:\n{}\n\nError: {}",
                tix_content, e
            );
        });
    }

    // -------------------------------------------------------------------------
    // Integration test (requires nix, run with `cargo test -- --ignored`)
    // -------------------------------------------------------------------------

    #[test]
    #[ignore]
    fn integration_nixos_eval() {
        let opts = NixosOptions {
            common: CommonOptions {
                nixpkgs: None,
                flake: None,
                from_json: None,
                output: None,
                max_depth: 4, // shallow for speed
                descriptions: false,
                source_roots: Vec::new(),
            },
            hostname: None,
        };
        let tree = invoke_nix_eval(&opts).expect("nix eval should succeed");
        assert!(!tree.options.is_empty(), "option tree should not be empty");

        // The tree should contain common top-level namespaces.
        assert!(
            tree.options.contains_key("services") || tree.options.contains_key("networking"),
            "expected common NixOS option namespaces"
        );

        // Generate .tix and verify it parses.
        let tix_content = generate_tix_file_with_docs(&tree, &StubKind::Nixos, false, &[]);
        comment_parser::parse_tix_file(&tix_content).unwrap_or_else(|e| {
            // Write to a temp file for debugging.
            let tmp = std::env::temp_dir().join("tix-nixos-stubs-debug.tix");
            let _ = std::fs::write(&tmp, &tix_content);
            panic!(
                "Integration: generated .tix failed to parse (saved to {}):\n{}",
                tmp.display(),
                e
            );
        });
    }

    /// A submodule holding the whole option set (`specialisation.<name>
    /// .configuration`) refers to the config type; others get aliases.
    #[test]
    fn submodule_refs_render_as_aliases() {
        let json = r#"{
          "_tixRootKey": "root",
          "_tixOptions": {
            "specialisation": { "_isOption": true, "typeInfo": { "type": "attrsOf",
              "elem": { "type": "submoduleRef", "key": "spec" } } }
          },
          "_tixSubmodules": {
            "spec": { "path": ["specialisation", "<name>"], "options": {
              "configuration": { "_isOption": true, "typeInfo": { "type": "submoduleRef", "key": "root" } }
            } },
            "root": { "path": ["specialisation", "<name>", "configuration"], "options": {} }
          }
        }"#;
        let tree = OptionTree::parse(json.as_bytes()).unwrap();
        let content = generate_tix_file_with_docs(&tree, &StubKind::HomeManager, false, &[]);

        assert!(
            content.contains("specialisation: { _: HomeManagerSpecialisation },"),
            "{content}"
        );
        assert!(
            content.contains(
                "type HomeManagerSpecialisation = {\n  configuration: HomeManagerConfig,"
            ),
            "{content}"
        );
        assert!(
            !content.contains("type HomeManagerSpecialisationConfiguration"),
            "{content}"
        );
        comment_parser::parse_tix_file(&content).unwrap();
    }

    /// Options holding code are typed as its language, by path: in the
    /// tree, in submodule records and through `nullOr`.
    #[test]
    fn code_options_are_embedded_languages() {
        let s = r#"{ "type": "primitive", "value": "string" }"#;
        let json = format!(
            r#"{{
          "_tixRootKey": "root",
          "_tixOptions": {{
            "systemd": {{ "_isOption": false, "children": {{
              "services": {{ "_isOption": true, "typeInfo": {{ "type": "attrsOf",
                "elem": {{ "type": "submoduleRef", "key": "unit" }} }} }}
            }} }},
            "environment": {{ "_isOption": false, "children": {{
              "interactiveShellInit": {{ "_isOption": true, "typeInfo": {s} }},
              "variables": {{ "_isOption": true, "typeInfo": {s} }}
            }} }},
            "programs": {{ "_isOption": false, "children": {{
              "fish": {{ "_isOption": false, "children": {{
                "interactiveShellInit": {{ "_isOption": true, "typeInfo": {s} }}
              }} }},
              "neovim": {{ "_isOption": false, "children": {{
                "extraLuaConfig": {{ "_isOption": true, "typeInfo": {{ "type": "nullOr", "elem": {s} }} }}
              }} }}
            }} }}
          }},
          "_tixSubmodules": {{
            "unit": {{ "path": ["boot", "initrd", "systemd", "services", "<name>"], "options": {{
              "script": {{ "_isOption": true, "typeInfo": {s} }},
              "description": {{ "_isOption": true, "typeInfo": {s} }}
            }} }},
            "root": {{ "path": [], "options": {{}} }}
          }}
        }}"#
        );
        let tree = OptionTree::parse(json.as_bytes()).unwrap();
        let content = generate_tix_file_with_docs(&tree, &StubKind::Nixos, false, &[]);

        for expected in [
            "script: Bash,",
            "description: string,",
            "interactiveShellInit: Bash,",
            "variables: string,",
            "interactiveShellInit: Fish,",
            "extraLuaConfig: Lua | null,",
        ] {
            assert!(content.contains(expected), "{expected}:\n{content}");
        }
        comment_parser::parse_tix_file(&content).unwrap();
    }

    #[test]
    fn round_trip_home_manager_kind() {
        let mut tree = BTreeMap::new();
        tree.insert(
            "enable".to_string(),
            OptionNode::Option(OptionLeaf {
                _is_option: true,
                type_info: NixosTypeInfo::Primitive {
                    value: "bool".into(),
                },
                description: None,
                has_default: false,
                pos: None,
            }),
        );
        tree.insert(
            "home".to_string(),
            OptionNode::Namespace(NamespaceNode {
                _is_option: false,
                children: {
                    let mut m = BTreeMap::new();
                    m.insert(
                        "username".to_string(),
                        OptionNode::Option(OptionLeaf {
                            _is_option: true,
                            type_info: NixosTypeInfo::Primitive {
                                value: "string".into(),
                            },
                            description: None,
                            has_default: false,
                            pos: None,
                        }),
                    );
                    m.insert(
                        "homeDirectory".to_string(),
                        OptionNode::Option(OptionLeaf {
                            _is_option: true,
                            type_info: NixosTypeInfo::Primitive {
                                value: "path".into(),
                            },
                            description: None,
                            has_default: false,
                            pos: None,
                        }),
                    );
                    m.insert(
                        "packages".to_string(),
                        OptionNode::Option(OptionLeaf {
                            _is_option: true,
                            type_info: NixosTypeInfo::List {
                                elem: Box::new(NixosTypeInfo::Package),
                            },
                            description: None,
                            has_default: false,
                            pos: None,
                        }),
                    );
                    m
                },
                pos: None,
            }),
        );

        let tix_content = generate_tix_file(&tree, &StubKind::HomeManager);

        // Should contain HomeManagerConfig type and context val declarations.
        assert!(tix_content.contains("type HomeManagerConfig"));
        assert!(tix_content.contains("val config :: HomeManagerConfig;"));
        assert!(tix_content.contains("val lib :: Lib;"));
        assert!(tix_content.contains("val pkgs :: Pkgs;"));
        assert!(tix_content.contains("val osConfig :: { ... };"));

        comment_parser::parse_tix_file(&tix_content).unwrap_or_else(|e| {
            panic!(
                "HM generated .tix failed to parse:\n{}\n\nError: {}",
                tix_content, e
            );
        });
    }

    #[test]
    #[ignore]
    fn integration_home_manager_eval() {
        let opts = HomeManagerOptions {
            common: CommonOptions {
                nixpkgs: None,
                flake: None,
                from_json: None,
                output: None,
                max_depth: 3, // shallow for speed
                descriptions: false,
                source_roots: Vec::new(),
            },
            home_manager: None,
            username: None,
        };
        let tree = invoke_hm_nix_eval(&opts).expect("nix eval should succeed");
        assert!(!tree.options.is_empty(), "option tree should not be empty");

        // HM option tree should contain common top-level namespaces.
        assert!(
            tree.options.contains_key("home") || tree.options.contains_key("programs"),
            "expected common Home Manager option namespaces, got: {:?}",
            tree.options.keys().collect::<Vec<_>>()
        );

        let tix_content = generate_tix_file_with_docs(&tree, &StubKind::HomeManager, false, &[]);
        comment_parser::parse_tix_file(&tix_content).unwrap_or_else(|e| {
            let tmp = std::env::temp_dir().join("tix-hm-stubs-debug.tix");
            let _ = std::fs::write(&tmp, &tix_content);
            panic!(
                "Integration: generated HM .tix failed to parse (saved to {}):\n{}",
                tmp.display(),
                e
            );
        });
    }

    // -------------------------------------------------------------------------
    // Field name quoting
    // -------------------------------------------------------------------------

    #[test]
    fn needs_quoting_plain_idents() {
        assert!(!needs_quoting("enable"));
        assert!(!needs_quoting("hostName"));
        assert!(!needs_quoting("systemd-boot"));
        assert!(!needs_quoting("2bwm"));
        assert!(!needs_quoting("_1password"));
    }

    #[test]
    fn needs_quoting_dotted_names() {
        assert!(needs_quoting("net.core.rmem_max"));
        assert!(needs_quoting("com.apple.controlcenter"));
        assert!(needs_quoting("NSGlobalDomain.AppleShowAllExtensions"));
    }

    #[test]
    fn needs_quoting_edge_cases() {
        assert!(needs_quoting(""));
        assert!(needs_quoting("_")); // reserved for dyn_field
    }

    #[test]
    fn round_trip_with_dotted_names() {
        let mut sysctl = BTreeMap::new();
        sysctl.insert(
            "net.core.rmem_max".to_string(),
            OptionNode::Option(OptionLeaf {
                _is_option: true,
                type_info: NixosTypeInfo::Primitive {
                    value: "string".into(),
                },
                description: None,
                has_default: false,
                pos: None,
            }),
        );

        let mut tree = BTreeMap::new();
        tree.insert(
            "sysctl".to_string(),
            OptionNode::Namespace(NamespaceNode {
                _is_option: false,
                children: sysctl,
                pos: None,
            }),
        );

        let tix_content = generate_tix_file(&tree, &StubKind::Nixos);
        assert!(tix_content.contains(r#""net.core.rmem_max": string"#));

        comment_parser::parse_tix_file(&tix_content).unwrap_or_else(|e| {
            panic!(
                "Dotted-name .tix failed to parse:\n{}\n\nError: {}",
                tix_content, e
            );
        });
    }

    // -------------------------------------------------------------------------
    // Doc comment generation
    // -------------------------------------------------------------------------

    #[test]
    fn doc_comments_emitted_with_descriptions() {
        let mut tree = BTreeMap::new();
        tree.insert(
            "enable".to_string(),
            OptionNode::Option(OptionLeaf {
                _is_option: true,
                type_info: NixosTypeInfo::Primitive {
                    value: "bool".into(),
                },
                description: Some("Whether to enable the service.".to_string()),
                has_default: false,
                pos: None,
            }),
        );
        tree.insert(
            "port".to_string(),
            OptionNode::Option(OptionLeaf {
                _is_option: true,
                type_info: NixosTypeInfo::Primitive {
                    value: "int".into(),
                },
                description: None,
                has_default: false,
                pos: None,
            }),
        );

        let tix_content =
            generate_tix_file_with_docs(&OptionTree::plain(tree), &StubKind::Nixos, true, &[]);

        // The doc comment should appear before the `enable` field.
        assert!(
            tix_content.contains("## Whether to enable the service."),
            "Expected doc comment in output:\n{tix_content}"
        );
        // The `port` field should NOT have a doc comment.
        assert!(
            !tix_content.contains("## \n  port"),
            "Unexpected empty doc comment for port:\n{tix_content}"
        );

        // The output should still parse correctly with doc comments.
        comment_parser::parse_tix_file(&tix_content).unwrap_or_else(|e| {
            panic!(
                "Doc comment .tix failed to parse:\n{}\n\nError: {}",
                tix_content, e
            );
        });
    }

    #[test]
    fn doc_comments_round_trip_with_field_docs() {
        let mut tree = BTreeMap::new();
        let mut services = BTreeMap::new();
        services.insert(
            "enable".to_string(),
            OptionNode::Option(OptionLeaf {
                _is_option: true,
                type_info: NixosTypeInfo::Primitive {
                    value: "bool".into(),
                },
                description: Some("Whether to enable OpenSSH.".to_string()),
                has_default: false,
                pos: None,
            }),
        );
        tree.insert(
            "services".to_string(),
            OptionNode::Namespace(NamespaceNode {
                _is_option: false,
                children: services,
                pos: None,
            }),
        );

        let tix_content =
            generate_tix_file_with_docs(&OptionTree::plain(tree), &StubKind::Nixos, true, &[]);

        // Parse the generated file.
        let file = comment_parser::parse_tix_file(&tix_content).unwrap_or_else(|e| {
            panic!(
                "Generated .tix with docs failed to parse:\n{}\n\nError: {}",
                tix_content, e
            );
        });

        // The field doc should be collected during parsing.
        assert!(
            !file.field_docs.is_empty(),
            "Expected field docs to be collected from generated output"
        );

        // Load into a registry and verify doc index is populated.
        let mut registry = lang_check::aliases::TypeAliasRegistry::new();
        registry.load_tix_file(&file);

        let path = vec![
            smol_str::SmolStr::from("services"),
            smol_str::SmolStr::from("enable"),
        ];
        assert_eq!(
            registry
                .docs
                .field_doc("NixosConfig", &path)
                .map(|s| s.as_str()),
            Some("Whether to enable OpenSSH."),
        );
    }

    #[test]
    fn no_doc_comments_without_flag() {
        let mut tree = BTreeMap::new();
        tree.insert(
            "enable".to_string(),
            OptionNode::Option(OptionLeaf {
                _is_option: true,
                type_info: NixosTypeInfo::Primitive {
                    value: "bool".into(),
                },
                description: Some("Whether to enable.".to_string()),
                has_default: false,
                pos: None,
            }),
        );

        // Without descriptions flag.
        let tix_content = generate_tix_file(&tree, &StubKind::Nixos);
        assert!(
            !tix_content.contains("##"),
            "Should not contain doc comments without flag:\n{tix_content}"
        );
    }

    // -------------------------------------------------------------------------
    // gen-stubs pkgs
    // -------------------------------------------------------------------------

    /// Helper to build a flat PkgTree entry (no children).
    fn pkg(nix_type: &str, is_derivation: bool) -> PkgClassification {
        PkgClassification {
            nix_type: nix_type.to_string(),
            is_derivation,
            children: None,
            alias_of: None,
            has_functor: false,
            function_args: None,
            pos: None,
        }
    }

    /// Helper to build a sub-package-set entry with children.
    fn pkg_with_children(children: PkgTree) -> PkgClassification {
        PkgClassification {
            nix_type: "set".to_string(),
            is_derivation: false,
            children: Some(children),
            alias_of: None,
            has_functor: false,
            function_args: None,
            pos: None,
        }
    }

    /// Helper to build an alias entry pointing at another package set.
    fn pkg_alias(target: &str) -> PkgClassification {
        PkgClassification {
            nix_type: "set".to_string(),
            is_derivation: false,
            children: None,
            alias_of: Some(target.to_string()),
            has_functor: false,
            function_args: None,
            pos: None,
        }
    }

    /// Helper to build a callable attrset (has __functor).
    fn pkg_functor() -> PkgClassification {
        PkgClassification {
            nix_type: "set".to_string(),
            is_derivation: false,
            children: None,
            alias_of: None,
            has_functor: true,
            function_args: None,
            pos: None,
        }
    }

    /// Helper to build a lambda with known parameter names.
    fn pkg_lambda_with_args(args: Vec<(&str, bool)>) -> PkgClassification {
        let function_args: std::collections::BTreeMap<String, bool> =
            args.into_iter().map(|(k, v)| (k.to_string(), v)).collect();
        PkgClassification {
            nix_type: "lambda".to_string(),
            is_derivation: false,
            children: None,
            alias_of: None,
            has_functor: false,
            function_args: Some(function_args),
            pos: None,
        }
    }

    #[test]
    fn generate_pkgs_tix_derivations() {
        let mut tree = PkgTree::new();
        tree.insert("hello".to_string(), pkg("set", true));
        tree.insert("coreutils".to_string(), pkg("set", true));
        let tix = generate_pkgs_tix(&tree, &[]);
        assert!(tix.contains("val hello :: Derivation;"));
        assert!(tix.contains("val coreutils :: Derivation;"));
    }

    #[test]
    fn generate_pkgs_tix_attrsets_and_functions() {
        let mut tree = PkgTree::new();
        tree.insert("xorg".to_string(), pkg("set", false));
        tree.insert("someFunc".to_string(), pkg("lambda", false));
        let tix = generate_pkgs_tix(&tree, &[]);
        assert!(tix.contains("val xorg :: { ... };"));
        assert!(tix.contains("val someFunc :: a -> b;"));
    }

    #[test]
    fn generate_pkgs_tix_skips_other_types() {
        let mut tree = PkgTree::new();
        tree.insert("version".to_string(), pkg("string", false));
        tree.insert("hello".to_string(), pkg("set", true));
        let tix = generate_pkgs_tix(&tree, &[]);
        assert!(!tix.contains("val version"));
        assert!(tix.contains("val hello :: Derivation;"));
    }

    #[test]
    fn generate_pkgs_tix_wrapped_in_module() {
        let mut tree = PkgTree::new();
        tree.insert("hello".to_string(), pkg("set", true));
        let tix = generate_pkgs_tix(&tree, &[]);
        assert!(
            tix.contains("module pkgs {"),
            "should wrap vals in module pkgs"
        );
        assert!(tix.contains('}'), "module should be closed");
    }

    #[test]
    fn generate_pkgs_tix_merges_with_builtins() {
        // Verify that loading generated pkgs stubs alongside the built-in stubs
        // merges into the Pkgs alias, giving both hand-curated and generated fields.
        let mut tree = PkgTree::new();
        tree.insert("hello".to_string(), pkg("set", true));
        let tix = generate_pkgs_tix(&tree, &[]);
        let file = comment_parser::parse_tix_file(&tix).expect("should parse");

        let mut registry = lang_check::aliases::TypeAliasRegistry::with_builtins();
        registry.load_tix_file(&file);

        let pkgs_ty = registry.get("Pkgs").expect("Pkgs alias should exist");
        match pkgs_ty {
            comment_parser::ParsedTy::AttrSet(attr) => {
                // Hand-curated field from built-in stubs.
                assert!(
                    attr.fields.contains_key("stdenv"),
                    "should keep built-in stdenv"
                );
                // Generated field from the pkgs stubs.
                assert!(
                    attr.fields.contains_key("hello"),
                    "should have generated hello"
                );
            }
            other => panic!("expected AttrSet for Pkgs, got: {other:?}"),
        }
    }

    #[test]
    fn generate_pkgs_tix_round_trip_parses() {
        let mut tree = PkgTree::new();
        tree.insert("hello".to_string(), pkg("set", true));
        tree.insert("pythonPackages".to_string(), pkg("set", false));
        tree.insert("buildSomething".to_string(), pkg("lambda", false));
        let tix = generate_pkgs_tix(&tree, &[]);
        comment_parser::parse_tix_file(&tix).unwrap_or_else(|e| {
            panic!(
                "Generated pkgs .tix failed to parse:\n{}\n\nError: {}",
                tix, e
            );
        });
    }

    // -------------------------------------------------------------------------
    // gen-stubs pkgs: recursive sub-package-sets
    // -------------------------------------------------------------------------

    #[test]
    fn deserialize_recursive_pkg_tree() {
        let json = r#"{
            "hello": { "type": "set", "is_derivation": true },
            "llvmPackages": {
                "type": "set", "is_derivation": false,
                "children": {
                    "clang": { "type": "set", "is_derivation": true },
                    "llvm": { "type": "set", "is_derivation": true }
                }
            }
        }"#;
        let tree: PkgTree = serde_json::from_str(json).unwrap();
        assert_eq!(tree.len(), 2);
        assert!(tree["hello"].is_derivation);
        let children = tree["llvmPackages"].children.as_ref().unwrap();
        assert_eq!(children.len(), 2);
        assert!(children["clang"].is_derivation);
        assert!(children["llvm"].is_derivation);
    }

    #[test]
    fn generate_pkgs_tix_nested_modules() {
        let mut children = PkgTree::new();
        children.insert("clang".to_string(), pkg("set", true));
        children.insert("llvm".to_string(), pkg("set", true));

        let mut tree = PkgTree::new();
        tree.insert("hello".to_string(), pkg("set", true));
        tree.insert("llvmPackages".to_string(), pkg_with_children(children));

        let tix = generate_pkgs_tix(&tree, &[]);
        assert!(tix.contains("val hello :: Derivation;"));
        assert!(
            tix.contains("module llvmPackages {"),
            "sub-package-set should become nested module"
        );
        assert!(
            tix.contains("val clang :: Derivation;"),
            "children should be emitted inside nested module"
        );
        assert!(tix.contains("val llvm :: Derivation;"));
    }

    #[test]
    fn generate_pkgs_tix_nested_round_trip_parses() {
        let mut children = PkgTree::new();
        children.insert("clang".to_string(), pkg("set", true));
        children.insert("buildTools".to_string(), pkg("lambda", false));

        let mut tree = PkgTree::new();
        tree.insert("hello".to_string(), pkg("set", true));
        tree.insert("llvmPackages".to_string(), pkg_with_children(children));
        tree.insert("buildSomething".to_string(), pkg("lambda", false));

        let tix = generate_pkgs_tix(&tree, &[]);
        comment_parser::parse_tix_file(&tix).unwrap_or_else(|e| {
            panic!(
                "Generated nested pkgs .tix failed to parse:\n{}\n\nError: {}",
                tix, e
            );
        });
    }

    #[test]
    fn generate_pkgs_tix_nested_merges_with_builtins() {
        // Nested modules should merge into the Pkgs alias alongside built-in stubs.
        let mut children = PkgTree::new();
        children.insert("clang".to_string(), pkg("set", true));

        let mut tree = PkgTree::new();
        tree.insert("hello".to_string(), pkg("set", true));
        tree.insert("llvmPackages".to_string(), pkg_with_children(children));

        let tix = generate_pkgs_tix(&tree, &[]);
        let file = comment_parser::parse_tix_file(&tix).expect("should parse");

        let mut registry = lang_check::aliases::TypeAliasRegistry::with_builtins();
        registry.load_tix_file(&file);

        let pkgs_ty = registry.get("Pkgs").expect("Pkgs alias should exist");
        match pkgs_ty {
            comment_parser::ParsedTy::AttrSet(attr) => {
                assert!(
                    attr.fields.contains_key("hello"),
                    "should have generated hello"
                );
                assert!(
                    attr.fields.contains_key("llvmPackages"),
                    "should have generated llvmPackages"
                );
            }
            other => panic!("expected AttrSet for Pkgs, got: {other:?}"),
        }
    }

    #[test]
    fn generate_pkgs_tix_empty_children_becomes_val() {
        // An attrset with empty children should not become a module.
        let mut tree = PkgTree::new();
        tree.insert("emptySet".to_string(), pkg_with_children(PkgTree::new()));
        let tix = generate_pkgs_tix(&tree, &[]);
        assert!(
            tix.contains("val emptySet :: { ... };"),
            "empty children should fall back to val: {tix}"
        );
        assert!(
            !tix.contains("module emptySet"),
            "should not emit module for empty children"
        );
    }

    #[test]
    fn generate_pkgs_tix_invalid_names_skipped() {
        // Names requiring quoting (dots, `+`, etc.) can't be used in val/module
        // declarations — the .tix grammar only supports bare identifiers there.
        // These names are skipped entirely.
        let mut children = PkgTree::new();
        children.insert("inner".to_string(), pkg("set", true));

        let mut tree = PkgTree::new();
        tree.insert("name.with.dots".to_string(), pkg_with_children(children));
        tree.insert("m+".to_string(), pkg("set", true));
        tree.insert("hello".to_string(), pkg("set", true));
        let tix = generate_pkgs_tix(&tree, &[]);
        assert!(
            !tix.contains("name.with.dots"),
            "dotted name should be skipped: {tix}"
        );
        assert!(!tix.contains("m+"), "m+ should be skipped: {tix}");
        assert!(tix.contains("val hello :: Derivation;"));
        comment_parser::parse_tix_file(&tix).unwrap_or_else(|e| {
            panic!("Skipped-names pkgs .tix failed to parse:\n{tix}\n\nError: {e}");
        });
    }

    // -------------------------------------------------------------------------
    // gen-stubs pkgs: alias detection
    // -------------------------------------------------------------------------

    #[test]
    fn deserialize_alias_of_field() {
        let json = r#"{
            "python3Packages": {
                "type": "set", "is_derivation": false,
                "alias_of": "python313Packages"
            },
            "python313Packages": {
                "type": "set", "is_derivation": false,
                "children": {
                    "numpy": { "type": "set", "is_derivation": true }
                }
            }
        }"#;
        let tree: PkgTree = serde_json::from_str(json).unwrap();
        assert_eq!(
            tree["python3Packages"].alias_of.as_deref(),
            Some("python313Packages")
        );
        assert!(tree["python313Packages"].children.is_some());
        assert!(tree["python313Packages"].alias_of.is_none());
    }

    #[test]
    fn generate_pkgs_tix_alias_emits_type_ref() {
        let mut children = PkgTree::new();
        children.insert("numpy".to_string(), pkg("set", true));

        let mut tree = PkgTree::new();
        tree.insert("python313Packages".to_string(), pkg_with_children(children));
        tree.insert(
            "python3Packages".to_string(),
            pkg_alias("python313Packages"),
        );

        let tix = generate_pkgs_tix(&tree, &[]);
        assert!(
            tix.contains("module python313Packages {"),
            "should emit module for recursed set: {tix}"
        );
        assert!(
            tix.contains("val python3Packages :: Python313Packages;"),
            "alias should reference capitalized module type: {tix}"
        );
        assert!(
            !tix.contains("module python3Packages"),
            "alias should not become a module: {tix}"
        );
    }

    #[test]
    fn generate_pkgs_tix_alias_round_trip_parses() {
        let mut children = PkgTree::new();
        children.insert("numpy".to_string(), pkg("set", true));
        children.insert("pandas".to_string(), pkg("set", true));

        let mut tree = PkgTree::new();
        tree.insert("hello".to_string(), pkg("set", true));
        tree.insert("python313Packages".to_string(), pkg_with_children(children));
        tree.insert(
            "python3Packages".to_string(),
            pkg_alias("python313Packages"),
        );

        let tix = generate_pkgs_tix(&tree, &[]);
        comment_parser::parse_tix_file(&tix).unwrap_or_else(|e| {
            panic!("Alias pkgs .tix failed to parse:\n{tix}\n\nError: {e}");
        });
    }

    #[test]
    fn generate_pkgs_tix_alias_resolves_in_registry() {
        // Verify that the alias type reference can be resolved through
        // the TypeAliasRegistry after loading the generated stubs.
        let mut children = PkgTree::new();
        children.insert("numpy".to_string(), pkg("set", true));

        let mut tree = PkgTree::new();
        tree.insert("python313Packages".to_string(), pkg_with_children(children));
        tree.insert(
            "python3Packages".to_string(),
            pkg_alias("python313Packages"),
        );

        let tix = generate_pkgs_tix(&tree, &[]);
        let file = comment_parser::parse_tix_file(&tix).expect("should parse");

        let mut registry = lang_check::aliases::TypeAliasRegistry::with_builtins();
        registry.load_tix_file(&file);

        let pkgs_ty = registry.get("Pkgs").expect("Pkgs alias should exist");
        match pkgs_ty {
            comment_parser::ParsedTy::AttrSet(attr) => {
                // The alias should resolve to a Reference to the module type.
                match attr.fields.get("python3Packages") {
                    Some(comment_parser::ParsedTyRef(ty)) => match ty.as_ref() {
                        comment_parser::ParsedTy::TyVar(
                            comment_parser::TypeVarValue::Reference(name),
                        ) => {
                            assert_eq!(
                                name.as_str(),
                                "Python313Packages",
                                "alias val should reference the capitalized module type"
                            );
                        }
                        other => panic!("expected Reference for python3Packages, got: {other:?}"),
                    },
                    other => panic!("expected ParsedTyRef for python3Packages, got: {other:?}"),
                }
                // The module target itself should exist as a type alias.
                assert!(
                    registry.get("Python313Packages").is_some(),
                    "Python313Packages type alias should exist from module declaration"
                );
            }
            other => panic!("expected AttrSet for Pkgs, got: {other:?}"),
        }
    }

    /// nixpkgs' self-references (`pkgs.pkgs`, `buildPackages`, `pkgsStatic`, ...)
    /// are classified as aliases of `pkgs`, so they emit `val name :: Pkgs;`
    /// instead of `{ ... }`. Needs nix; skipped without it.
    #[test]
    fn classify_pkgs_self_references_as_pkgs_alias() {
        let dir = tempfile::tempdir().unwrap();
        std::fs::write(
            dir.path().join("default.nix"),
            r#"{ }: let self = {
                pkgs = self;
                buildPackages = self;
                pkgsCross = { };
                stdenv = { };
                hello = { type = "derivation"; };
                opaque = { };
              }; in self"#,
        )
        .unwrap();

        let tree = match invoke_pkgs_classify(&Some(dir.path().to_path_buf()), 1) {
            Ok(tree) => tree,
            Err(e) => {
                eprintln!("skipping: nix eval unavailable: {e}");
                return;
            }
        };

        for name in ["pkgs", "buildPackages"] {
            assert_eq!(tree[name].alias_of.as_deref(), Some("pkgs"), "{name}");
        }
        for name in ["pkgsCross", "stdenv", "opaque"] {
            assert_eq!(tree[name].alias_of, None, "{name}");
        }

        let tix = generate_pkgs_tix(&tree, &[]);
        assert!(tix.contains("val buildPackages :: Pkgs;"), "{tix}");
    }

    #[test]
    fn capitalize_helper() {
        assert_eq!(capitalize("python313Packages"), "Python313Packages");
        assert_eq!(capitalize("llvmPackages"), "LlvmPackages");
        assert_eq!(capitalize(""), "");
        assert_eq!(capitalize("a"), "A");
    }

    // -------------------------------------------------------------------------
    // gen-stubs pkgs: __functor detection
    // -------------------------------------------------------------------------

    #[test]
    fn deserialize_has_functor() {
        let json = r#"{
            "fetchurl": { "type": "set", "is_derivation": false, "has_functor": true },
            "hello": { "type": "set", "is_derivation": true }
        }"#;
        let tree: PkgTree = serde_json::from_str(json).unwrap();
        assert!(tree["fetchurl"].has_functor);
        assert!(!tree["hello"].has_functor);
    }

    #[test]
    fn generate_pkgs_tix_functor_emits_callable_attrset() {
        let mut tree = PkgTree::new();
        tree.insert("buildGoModule".to_string(), pkg_functor());
        tree.insert("hello".to_string(), pkg("set", true));
        let tix = generate_pkgs_tix(&tree, &[]);
        assert!(
            tix.contains("val buildGoModule :: { __functor: a -> b -> c, ... };"),
            "functor should emit __functor field: {tix}"
        );
        assert!(tix.contains("val hello :: Derivation;"));
    }

    #[test]
    fn generate_pkgs_tix_functor_round_trip_parses() {
        let mut tree = PkgTree::new();
        tree.insert("buildGoModule".to_string(), pkg_functor());
        tree.insert("hello".to_string(), pkg("set", true));
        let tix = generate_pkgs_tix(&tree, &[]);
        comment_parser::parse_tix_file(&tix).unwrap_or_else(|e| {
            panic!("Functor pkgs .tix failed to parse:\n{tix}\n\nError: {e}");
        });
    }

    // -------------------------------------------------------------------------
    // gen-stubs pkgs: functionArgs extraction
    // -------------------------------------------------------------------------

    #[test]
    fn deserialize_function_args() {
        let json = r#"{
            "mkDerivation": {
                "type": "lambda", "is_derivation": false,
                "function_args": { "name": false, "src": true, "buildInputs": true }
            }
        }"#;
        let tree: PkgTree = serde_json::from_str(json).unwrap();
        let args = tree["mkDerivation"].function_args.as_ref().unwrap();
        assert!(!args["name"]); // required
        assert!(args["src"]); // has default
        assert!(args["buildInputs"]); // has default
    }

    #[test]
    fn generate_pkgs_tix_lambda_with_args() {
        let mut tree = PkgTree::new();
        tree.insert(
            "myBuilder".to_string(),
            pkg_lambda_with_args(vec![("name", false), ("src", true)]),
        );
        let tix = generate_pkgs_tix(&tree, &[]);
        // BTreeMap sorts alphabetically: name, src
        assert!(
            tix.contains("val myBuilder :: { name: a, src?: b, ... } -> a;"),
            "should emit typed params with optional marker: {tix}"
        );
    }

    #[test]
    fn generate_pkgs_tix_lambda_empty_args_falls_back() {
        // A positional lambda (builtins.functionArgs returns {}) should still
        // get the generic `a -> b` signature.
        let mut tree = PkgTree::new();
        tree.insert("myFunc".to_string(), pkg_lambda_with_args(vec![]));
        let tix = generate_pkgs_tix(&tree, &[]);
        assert!(
            tix.contains("val myFunc :: a -> b;"),
            "empty functionArgs should fall back to a -> b: {tix}"
        );
    }

    #[test]
    fn generate_pkgs_tix_lambda_with_args_round_trip_parses() {
        let mut tree = PkgTree::new();
        tree.insert(
            "myBuilder".to_string(),
            pkg_lambda_with_args(vec![("name", false), ("src", true), ("buildInputs", true)]),
        );
        tree.insert("hello".to_string(), pkg("set", true));
        let tix = generate_pkgs_tix(&tree, &[]);
        comment_parser::parse_tix_file(&tix).unwrap_or_else(|e| {
            panic!("FunctionArgs pkgs .tix failed to parse:\n{tix}\n\nError: {e}");
        });
    }

    // -------------------------------------------------------------------------
    // gen-stubs pkgs: noise filtering
    // -------------------------------------------------------------------------

    #[test]
    fn generate_pkgs_tix_filters_noise_attrs() {
        let mut tree = PkgTree::new();
        tree.insert("hello".to_string(), pkg("set", true));
        tree.insert("override".to_string(), pkg("lambda", false));
        tree.insert("overrideDerivation".to_string(), pkg("lambda", false));
        tree.insert("overrideScope".to_string(), pkg("lambda", false));
        tree.insert("overrideScope'".to_string(), pkg("lambda", false));
        tree.insert("newScope".to_string(), pkg("lambda", false));
        tree.insert("recurseForDerivations".to_string(), pkg("set", false));
        let tix = generate_pkgs_tix(&tree, &[]);
        assert!(tix.contains("val hello :: Derivation;"));
        assert!(
            !tix.contains("override"),
            "noise attrs should be filtered: {tix}"
        );
        assert!(
            !tix.contains("newScope"),
            "noise attrs should be filtered: {tix}"
        );
        assert!(
            !tix.contains("recurseForDerivations"),
            "noise attrs should be filtered: {tix}"
        );
    }

    // -------------------------------------------------------------------------
    // gen-stubs pkgs: curated skip-list
    // -------------------------------------------------------------------------

    #[test]
    fn generate_pkgs_tix_skips_curated_top_level() {
        let mut tree = PkgTree::new();
        tree.insert("hello".to_string(), pkg("set", true));
        tree.insert("stdenv".to_string(), pkg("set", true));
        tree.insert("fetchurl".to_string(), pkg_functor());
        tree.insert("callPackage".to_string(), pkg("lambda", false));
        tree.insert("lib".to_string(), pkg("set", false));
        let tix = generate_pkgs_tix(&tree, &[]);
        assert!(tix.contains("val hello :: Derivation;"));
        assert!(
            !tix.contains("val stdenv"),
            "curated names should be skipped at top level: {tix}"
        );
        assert!(
            !tix.contains("val fetchurl"),
            "curated names should be skipped at top level: {tix}"
        );
        assert!(
            !tix.contains("val callPackage"),
            "curated names should be skipped at top level: {tix}"
        );
        assert!(
            !tix.contains("val lib"),
            "curated names should be skipped at top level: {tix}"
        );
    }

    #[test]
    fn generate_pkgs_tix_curated_names_allowed_in_nested_modules() {
        // Curated skip-list only applies at indent == 1 (top-level of module pkgs).
        // Inside nested modules (e.g. python3Packages.stdenv), these names should
        // still appear.
        let mut children = PkgTree::new();
        children.insert("stdenv".to_string(), pkg("set", true));
        children.insert("callPackage".to_string(), pkg("lambda", false));

        let mut tree = PkgTree::new();
        tree.insert("llvmPackages".to_string(), pkg_with_children(children));
        let tix = generate_pkgs_tix(&tree, &[]);
        assert!(
            tix.contains("val stdenv :: Derivation;"),
            "curated names should appear inside nested modules: {tix}"
        );
        assert!(
            tix.contains("val callPackage :: a -> b;"),
            "curated names should appear inside nested modules: {tix}"
        );
    }

    // -------------------------------------------------------------------------
    // gen-stubs pkgs: emit_function_args helper
    // -------------------------------------------------------------------------

    #[test]
    fn emit_function_args_formats_params() {
        let mut args = std::collections::BTreeMap::new();
        args.insert("buildInputs".to_string(), true);
        args.insert("name".to_string(), false);
        args.insert("src".to_string(), true);
        let result = emit_function_args(&args);
        // BTreeMap iterates alphabetically: buildInputs, name, src
        assert_eq!(result, "buildInputs?: a, name: b, src?: c");
    }
}
