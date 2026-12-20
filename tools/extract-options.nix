# ==============================================================================
# NixOS Option Tree → JSON Extractor
# ==============================================================================
#
# Walks the NixOS option tree and produces a JSON-serializable structure that
# tix can consume to generate `.tix` type stubs.
#
# Usage (standalone):
#   nix eval --json --expr 'import ./extract-options.nix { options = (import <nixpkgs/nixos> {}).options; }'
#
# Called by tix gen-stubs nixos — not intended for direct use.

{ options, maxDepth ? 8 }:

let
  # ============================================================================
  # Type Extraction
  # ============================================================================
  #
  # NixOS option types carry a `name` field that identifies the type constructor.
  # We pattern-match on this name to produce a JSON-friendly representation.
  # Some types wrap inner types (listOf, attrsOf, nullOr, etc.) that we recurse
  # into. Unknown types fall through to `{ type = "anything"; }`.
  #
  # When `name` isn't recognized, `functor.name` is tried: it survives renames
  # such as `strMatching "..." // { name = "kernelParam"; }` and names the base
  # of `addCheck`-derived types (`ints.u16` is an `int`). Reading a functor
  # can fail uncatchably, so types known to have a broken one skip it.

  brokenFunctors = [
    "matrixOf" # nixos/modules/services/misc/autorandr.nix: lib.types.elemTypeFunctor doesn't exist
  ];

  extractType = depth: path: optType:
    let
      name = optType.name or "";
      byName = extractNamed depth path name optType;
    in
    if byName.type != "anything" || builtins.elem name brokenFunctors then byName
    else extractNamed depth path (optType.functor.name or "") optType;

  extractNamed = depth: path: name: optType:
    # --- Primitive types (extracted regardless of depth) ---
    if name == "str" || name == "separatedString" || name == "lines"
            || name == "commas" || name == "envVar" || name == "nonEmptyStr"
            || name == "singleLineStr" || name == "strMatching" then
      { type = "primitive"; value = "string"; }

    else if name == "int" || name == "ints.signed" || name == "ints.unsigned"
            || name == "ints.positive" || name == "ints.s8" || name == "ints.s16"
            || name == "ints.s32" || name == "ints.u8" || name == "ints.u16"
            || name == "ints.u32" || name == "port" then
      { type = "primitive"; value = "int"; }

    else if name == "bool" || name == "boolByOr" then
      { type = "primitive"; value = "bool"; }

    else if name == "float" then
      { type = "primitive"; value = "float"; }

    else if name == "path" then
      { type = "primitive"; value = "path"; }

    # --- Package type (a derivation, no recursion needed) ---
    else if name == "package" then
      { type = "package"; }

    # --- Enum (no recursion needed) ---
    else if name == "enum" then
      { type = "enum"; }

    # --- Anything/raw (no recursion needed) ---
    else if name == "anything" || name == "raw" || name == "unspecified" then
      { type = "anything"; }

    # --- Wrapper types (same depth: they add no nesting) ---
    # nullOr: the inner type decides whether to strip `| null` (e.g.
    # `nullOr path` vs `nullOr (attrsOf ...)`).
    else if name == "nullOr" then
      let inner = builtins.tryEval (extractType depth path optType.nestedTypes.elemType);
      in { type = "nullOr"; elem = if inner.success then inner.value else { type = "anything"; }; }

    else if name == "uniq" || name == "unique" then
      let inner = builtins.tryEval (extractType depth path optType.nestedTypes.elemType);
      in if inner.success then inner.value else { type = "anything"; }

    else if name == "coercedTo" then
      # coercedTo wraps a final type — extract it
      let inner = builtins.tryEval (extractType depth path optType.nestedTypes.finalType);
      in if inner.success then inner.value else { type = "anything"; }

    # A submodule becomes a reference to its own record (see Submodules
    # below), so it needs no depth.
    else if name == "submodule" then
      let subOpts = builtins.tryEval (optType.getSubOptions [ ]);
      in if subOpts.success then submoduleRef path subOpts.value else { type = "anything"; }

    # --- Depth limit for compound types ---
    else if depth <= 0 then { type = "anything"; }

    # --- Compound types ---
    else if name == "listOf" then
      let inner = builtins.tryEval (extractType (depth - 1) (path ++ [ "*" ]) optType.nestedTypes.elemType);
      in { type = "list"; elem = if inner.success then inner.value else { type = "anything"; }; }

    else if name == "attrsOf" || name == "lazyAttrsOf" then
      let inner = builtins.tryEval (extractType (depth - 1) (path ++ [ "<name>" ]) optType.nestedTypes.elemType);
      in { type = "attrsOf"; elem = if inner.success then inner.value else { type = "anything"; }; }

    else if name == "either" || name == "oneOf" then
      let
        left = builtins.tryEval (extractType (depth - 1) path optType.nestedTypes.left);
        right = builtins.tryEval (extractType (depth - 1) path optType.nestedTypes.right);
      in { type = "union"; members = builtins.filter (x: x != null) [
        (if left.success then left.value else null)
        (if right.success then right.value else null)
      ]; }

    else if name == "functionTo" then
      let inner = builtins.tryEval (extractType (depth - 1) path optType.nestedTypes.elemType);
      in { type = "function"; result = if inner.success then inner.value else { type = "anything"; }; }

    # --- Fallback ---
    else
      { type = "anything"; };


  # ============================================================================
  # `apply`
  # ============================================================================
  #
  # `apply` maps the merged value to the config value, so the declared type
  # no longer describes it. Functions can't be compared (or safely called), so
  # known applies are recognized from the source text at the binding:
  #   - `toString` (`apply = toString;`, `apply = x: toString x;`): string;
  #   - lib.mkRenamedOptionModule's `apply = x: use (toOf config);`: the
  #     renamed option's value, whose type the alias declares.
  # Any other `apply` gives anything.

  ident = "([A-Za-z_][A-Za-z0-9_'-]*)";
  toStringApply = "apply = (builtins[.])?toString;.*";
  toStringLambda = "apply = ${ident}: (builtins[.])?toString [(]?${ident}[)]?;.*";
  renameApply = "apply = x: use [(]toOf config[)];.*";

  # The source text from the `apply` binding to the end of its line; "" when
  # it isn't in a file (e.g. `--expr`).
  applySource = v:
    let
      pos = builtins.unsafeGetAttrPos "apply" v;
      inFile = pos != null && builtins.substring 0 1 pos.file == "/" && builtins.pathExists pos.file;
      lines = builtins.filter builtins.isString (builtins.split "\n" (builtins.readFile pos.file));
    in
    if inFile then builtins.substring (pos.column - 1) (-1) (builtins.elemAt lines (pos.line - 1)) else "";

  isToStringApply = src:
    let lambda = builtins.match toStringLambda src;
    in builtins.match toStringApply src != null
      || (lambda != null && builtins.elemAt lambda 0 == builtins.elemAt lambda 2);

  appliedType = depth: path: v:
    let src = applySource v;
    in
    if isToStringApply src then { type = "primitive"; value = "string"; }
    # A rename whose target is missing declares `submodule { }`.
    else if builtins.match renameApply src != null && !isEmptySubmodule v.type then extractType depth path v.type
    else { type = "anything"; };

  isEmptySubmodule = t:
    (t.name or "") == "submodule"
    && (builtins.tryEval (ownNames (t.getSubOptions [ ]) == [ ])).value or false;

  hasApply = v: (builtins.tryEval (v ? apply && v.apply != null)).value or false;

  # ============================================================================
  # Option Tree Walking
  # ============================================================================
  #
  # NixOS options form a tree where leaves are actual options (they have
  # `_type = "option"`) and branches are attribute sets grouping related options.
  # Internal attrs like `_module` are filtered out.

  isOption = v:
    let tried = builtins.tryEval (v._type or "");
    in tried.success && tried.value == "option";

  walkOptions = depth: path: opts:
    if depth <= 0 then {}
    else
      let
        names = builtins.tryEval (builtins.attrNames opts);
        safeNames = if names.success then
          builtins.filter (n: n != "_module" && n != "_freeformOptions") names.value
        else [];
      in
      builtins.listToAttrs (builtins.concatMap (name:
        let
          val = builtins.tryEval (builtins.getAttr name opts);
        in
        if !val.success then []
        else
          let
            v = val.value;
            # Source position of the attribute binding (for @source annotations).
            # For non-option namespace attrs, unsafeGetAttrPos is the only source.
            attrPos = (builtins.tryEval (builtins.unsafeGetAttrPos name opts)).value or null;
          in
          if isOption v then
            let
              typeInfo = builtins.tryEval (
                if hasApply v then appliedType maxDepth (path ++ [ name ]) v
                else extractType maxDepth (path ++ [ name ]) v.type
              );
              # Extract the option description. Handles three cases:
              #   1. Plain string: `description = "some text";`
              #   2. mdDoc attrset: `description = lib.mdDoc "some text";` → `{ _type = "mdDoc"; text = "..."; }`
              #   3. Missing/unevaluable: fall back to null
              rawDesc = builtins.tryEval (v.description or null);
              desc =
                if !rawDesc.success then null
                else if rawDesc.value == null then null
                else if builtins.isString rawDesc.value then rawDesc.value
                else if builtins.isAttrs rawDesc.value && (rawDesc.value.text or null) != null
                  then rawDesc.value.text
                else null;
              # For options, the module system provides declarationPositions
              # (file + line + column) which works even though unsafeGetAttrPos
              # returns null for programmatically assembled option attrsets.
              # Fall back to unsafeGetAttrPos if declarationPositions is absent.
              declPos = (builtins.tryEval (
                let
                  ps = v.declarationPositions or [];
                  # Some declarationPositions have null line/column (e.g.
                  # submodule type option defs). Filter to usable entries.
                  valid = builtins.filter
                    (p: p ? file && p.file != null && p ? line && p.line != null)
                    ps;
                  # Normalize: ensure column is never null (default to 0).
                  normalize = p: p // { column = p.column or 0; };
                in if valid == [] then null else normalize (builtins.head valid)
              )).value or null;
              pos = if declPos != null then declPos else attrPos;
            in [{
              inherit name;
              value = {
                _isOption = true;
                typeInfo = if typeInfo.success then typeInfo.value else { type = "anything"; };
                # Whether the option has any default declared. We do NOT
                # evaluate v.default because some defaults trigger uncatchable
                # native Nix errors (e.g. hardware.nvidia.open references an
                # unavailable package). The Rust stub generator uses this flag
                # together with the inner type to decide whether to strip | null.
              } // (if v ? default then { hasDefault = true; } else {})
                // (if desc != null then { description = desc; } else {})
                // (if pos != null then { inherit pos; } else {});
            }]
          else if builtins.isAttrs v then
            [{
              inherit name;
              value = {
                _isOption = false;
                children = walkOptions (depth - 1) (path ++ [ name ]) v;
              } // (if attrPos != null then { pos = attrPos; } else {});
            }]
          else []
      ) safeNames);

  # ============================================================================
  # Submodules
  # ============================================================================
  #
  # Each distinct submodule is walked once, as its own record; options of a
  # submodule type hold a `submoduleRef` to it. Submodules are identified by
  # their options' names, declaring files and type descriptions, so a
  # recursive submodule (or one holding the whole option set, like
  # `specialisation.<name>.configuration`) refers back instead of repeating.

  ownNames = opts: builtins.filter (n: n != "_module" && n != "_freeformOptions") (builtins.attrNames opts);

  keyEntry = opts: name:
    let
      v = opts.${name};
      info = builtins.tryEval (
        if isOption v
        then builtins.concatStringsSep ";" (map toString (v.declarations or [ ])) + ":" + (v.type.description or "")
        else "ns"
      );
    in
    name + "@" + (if info.success then info.value else "?");

  keyOf = opts: builtins.hashString "sha256" (builtins.concatStringsSep "," (map (keyEntry opts) (ownNames opts)));

  # `_sub` carries what the closure walks; `strip` drops it from the JSON.
  submoduleRef = path: opts: {
    type = "submoduleRef";
    key = keyOf opts;
    _sub = { inherit path opts; };
  };

  refsIn = node:
    if builtins.isList node then builtins.concatMap refsIn node
    else if !builtins.isAttrs node then [ ]
    else if node ? _sub then [ node ]
    else builtins.concatMap refsIn (builtins.attrValues node);

  strip = node:
    if builtins.isList node then map strip node
    else if !builtins.isAttrs node then node
    else builtins.mapAttrs (_: strip) (builtins.removeAttrs node [ "_sub" ]);

  rootKey = keyOf options;

  records = builtins.genericClosure {
    startSet = [ { key = rootKey; path = [ ]; tree = walkOptions maxDepth [ ] options; } ];
    operator = item: map (ref: {
      inherit (ref) key;
      inherit (ref._sub) path;
      tree = walkOptions maxDepth ref._sub.path ref._sub.opts;
    }) (refsIn item.tree);
  };

in
{
  _tixRootKey = rootKey;
  _tixOptions = strip (builtins.head records).tree;
  _tixSubmodules = builtins.listToAttrs (map (item: {
    name = item.key;
    value = { inherit (item) path; options = strip item.tree; };
  }) (builtins.tail records));
}
