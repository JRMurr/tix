# ==============================================================================
# Runtime Stubs Generation (standalone, parameterized)
# ==============================================================================
#
# Called by `tix` at runtime to generate stubs from a given nixpkgs (and
# optionally home-manager) store path. Also used by the flake's stubs.nix
# as the shared implementation.
#
# All arguments are store paths. `home-manager-path` is optional (null skips
# HM stub generation). `extract-options-nix` is the path to the option tree
# extraction helper.

{
  nixpkgs-path,
  tix-path,
  home-manager-path ? null,
  extract-options-nix ? (tix-path + "/share/tix/extract-options.nix"),
  lib-tix-path ? (tix-path + "/share/tix/lib.tix"),
  # In pure flake evaluation, builtins.currentSystem isn't available.
  # The flake passes system explicitly; runtime (impure) uses the default.
  system ? builtins.currentSystem,
  # User-supplied extra modules to append to the NixOS / HM options
  # evals. These make user-declared options visible in the generated
  # stubs (e.g. `options.myproj.dbUrl` in a user module shows up in
  # the resulting `nixos.tix`).
  extra-nixos-modules ? [ ],
  extra-hm-modules ? [ ],
}:

let
  pkgs = import nixpkgs-path { inherit system; };
  lib = pkgs.lib;

  # Suppress deprecation/rename warnings from the NixOS and Home Manager
  # module systems. We only inspect option *types*, not values.
  quietLib = lib.extend (
    _self: _super: {
      warn = _msg: x: x;
      warnIf =
        _cond: _msg: x:
        x;
      warnIfNot =
        _cond: _msg: x:
        x;
      trivial = _super.trivial // {
        warn = _msg: x: x;
        warnIf =
          _cond: _msg: x:
          x;
        warnIfNot =
          _cond: _msg: x:
          x;
      };
    }
  );

  # ============================================================================
  # NixOS option tree extraction
  # ============================================================================

  nixosOptions =
    (import (nixpkgs-path + "/nixos/lib/eval-config.nix") {
      lib = quietLib;
      system = pkgs.stdenv.hostPlatform.system;
      modules = [ { _module.check = false; } ] ++ extra-nixos-modules;
    }).options;

  nixosOptionsJson = builtins.toJSON (
    import extract-options-nix {
      options = nixosOptions;
      maxDepth = 8;
    }
  );

  # ============================================================================
  # Home Manager option tree extraction (only if home-manager-path is provided)
  # ============================================================================

  hmOptionsJson =
    if home-manager-path == null then
      null
    else
      let
        hmSrc = home-manager-path;
        # HM's own extension: its lib refers to `lib.hm`, so it must see the extended lib.
        extendedLib = import (hmSrc + "/modules/lib/stdlib-extended.nix") quietLib;
        hmModuleList = import (hmSrc + "/modules/modules.nix") {
          inherit pkgs;
          lib = extendedLib;
          check = false;
        };
        hmEval = extendedLib.evalModules {
          modules = hmModuleList ++ [
            {
              _module.check = false;
              _module.args = {
                # Override HM's own `pkgs` (misc/nixpkgs.nix), which forces `home.stateVersion`.
                # Modules reading `pkgs` while declaring options would otherwise throw and be
                # silently dropped by extract-options' tryEval.
                pkgs = extendedLib.mkForce pkgs;
                osConfig = { };
              };
            }
          ] ++ extra-hm-modules;
        };
      in
      builtins.toJSON (
        import extract-options-nix {
          options = hmEval.options;
          maxDepth = 8;
        }
      );

  # ============================================================================
  # Pkgs attribute classification
  # ============================================================================

  classifyPkgs = import nixpkgs-path {
    inherit (pkgs.stdenv.hostPlatform) system;
    config = {
      allowAliases = false;
    };
  };

  classifySet =
    depth: attrset:
    builtins.listToAttrs (
      builtins.concatMap (
        name:
        let
          v = builtins.tryEval (builtins.getAttr name attrset);
        in
        if !v.success then
          [ ]
        else
          let
            ty = builtins.typeOf v.value;
            isDrv = (builtins.tryEval ((v.value.type or null) == "derivation")).value or false;
            shouldRecurse =
              !isDrv
              && ty == "set"
              && depth > 0
              && ((builtins.tryEval (v.value.recurseForDerivations or false)).value or false);
            children = if shouldRecurse then classifySet (depth - 1) v.value else null;
            hasFunctor =
              !isDrv && ty == "set" && (builtins.tryEval (v.value ? __functor)).value or false;
            funcArgs =
              if ty == "lambda" then
                (builtins.tryEval (builtins.functionArgs v.value)).value or null
              else
                null;
            # Source position of the attribute binding (for @source annotations).
            # unsafeGetAttrPos works for attrs defined in literal attrsets
            # (e.g. all-packages.nix), but most callPackage results return null.
            # For derivations, fall back to meta.position ("file:line" string).
            attrPos = (builtins.tryEval (builtins.unsafeGetAttrPos name attrset)).value or null;
            metaPos =
              if attrPos != null || !isDrv then null
              else
                let
                  raw = (builtins.tryEval (v.value.meta.position or null)).value or null;
                in
                if raw == null then null
                else
                  # meta.position format: "/nix/store/...:line"
                  let
                    parts = lib.splitString ":" raw;
                    len = builtins.length parts;
                  in
                  if len >= 2 then {
                    # Rejoin all parts except the last (file path may not contain ":"
                    # but be defensive).
                    file = lib.concatStringsSep ":" (lib.take (len - 1) parts);
                    line = lib.toIntBase10 (builtins.elemAt parts (len - 1));
                    column = 0;
                  }
                  else null;
            pos = if attrPos != null then attrPos else metaPos;
          in
          [
            {
              inherit name;
              value =
                {
                  type = ty;
                  is_derivation = isDrv;
                }
                // (if hasFunctor then { has_functor = true; } else { })
                // (if funcArgs != null then { function_args = funcArgs; } else { })
                // (if children != null then { inherit children; } else { })
                // (if pos != null then { inherit pos; } else { });
            }
          ]
      ) (builtins.attrNames attrset)
    );

  namesOf = s: builtins.filter (n: n != "recurseForDerivations") (builtins.attrNames s);

  # Whole package sets (pkgs.pkgs, buildPackages, pkgsStatic, ...) alias
  # `pkgs` itself. Only top-level package sets carry both pkgsCross and stdenv.
  # Mirrors build_pkgs_classify_expr in crates/project/src/gen_stubs.rs.
  isPkgSet = v: (builtins.tryEval (v ? pkgsCross && v ? stdenv)).value or false;

  detectAliases =
    tree: attrset:
    let
      recursedNames = builtins.filter (name: (tree.${name} or { }) ? children) (
        builtins.attrNames tree
      );
    in
    builtins.mapAttrs (
      name: entry:
      if entry ? children || entry ? alias_of || entry.is_derivation || entry.type != "set" then
        entry
      else
        let
          val = builtins.tryEval (builtins.getAttr name attrset);
          hasExplicitFalse =
            val.success
            && val.value ? recurseForDerivations
            && val.value.recurseForDerivations == false;
        in
        if val.success && isPkgSet val.value then
          entry // { alias_of = "pkgs"; }
        else if !hasExplicitFalse then
          entry
        else
          let
            candNames = namesOf val.value;
            match = builtins.filter (
              rName: namesOf (builtins.getAttr rName attrset) == candNames
            ) recursedNames;
          in
          if match == [ ] then entry else entry // { alias_of = builtins.head match; }
    ) tree;

  pkgsClassificationJson = builtins.toJSON (detectAliases (classifySet 1 classifyPkgs) classifyPkgs);

  # ============================================================================
  # Convert JSON -> .tix using tix --from-json
  # ============================================================================

  nixosJsonFile = pkgs.writeText "nixos-options.json" nixosOptionsJson;
  pkgsJsonFile = pkgs.writeText "pkgs-classification.json" pkgsClassificationJson;
  hmJsonFile =
    if hmOptionsJson != null then pkgs.writeText "hm-options.json" hmOptionsJson else null;

  # Source root strings for @source annotations. We must use toString to
  # capture the exact store path that Nix used during evaluation (which
  # matches the paths in declarationPositions / unsafeGetAttrPos). Using
  # bare ${nixpkgs-path} in the derivation builder would create a
  # content-addressed copy with a different hash, causing a mismatch.
  nixpkgsSourceRoot = "nixpkgs=${toString nixpkgs-path}";
  hmSourceRoot =
    if home-manager-path != null
    then "home-manager=${toString home-manager-path}"
    else null;

in
pkgs.runCommand "tix-stubs"
  {
    nativeBuildInputs = [ pkgs.patchelf ];
  }
  ''
    # The tix binary is a content-addressed store path with no recorded
    # Nix references, so its glibc isn't in the sandbox closure. Copy it
    # locally and patch the interpreter to match this stdenv's glibc.
    install -m 755 ${tix-path}/bin/tix ./tix
    patchelf \
      --set-interpreter "$(cat ${pkgs.stdenv.cc}/nix-support/dynamic-linker)" \
      --set-rpath "${lib.makeLibraryPath [ pkgs.stdenv.cc.libc pkgs.stdenv.cc.cc.lib ]}" \
      ./tix

    mkdir -p $out
    ./tix stubs generate nixos --from-json ${nixosJsonFile} --descriptions \
      --source-root ${nixpkgsSourceRoot} -o $out/nixos.tix
    ${lib.optionalString (hmJsonFile != null) ''
      ./tix stubs generate home-manager --from-json ${hmJsonFile} --descriptions \
        --source-root ${nixpkgsSourceRoot} \
        ${lib.optionalString (hmSourceRoot != null) "--source-root ${hmSourceRoot}"} \
        -o $out/home-manager.tix
    ''}
    ./tix stubs generate pkgs --from-json ${pkgsJsonFile} \
      --source-root ${nixpkgsSourceRoot} -o $out/pkgs.tix
    cp ${lib-tix-path} $out/lib.tix
    # Parse caches: loading the big stubs reads these instead of parsing.
    ./tix stubs compile $out
  ''
