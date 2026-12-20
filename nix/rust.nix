{
  /**
    type: pkgs :: Pkgs
  */
  pkgs,
  crane,
  # Git short rev appended to the version (`0.1.0+abc1234`); null for plain.
  rev ? null,
}:

let
  lib = pkgs.lib;
  rustVersion = (pkgs.rust-bin.fromRustupToolchainFile ../rust-toolchain.toml);
  rustPlatform = pkgs.makeRustPlatform {
    cargo = rustVersion;
    rustc = rustVersion;
  };

  craneLib = (crane.mkLib pkgs).overrideToolchain rustVersion;

  baseVersion = (builtins.fromTOML (builtins.readFile ../Cargo.toml)).workspace.package.version;
  fullVersion = if rev == null then baseVersion else "${baseVersion}+${rev}";

  fs = lib.fileset;
  src = fs.toSource {
    root = ./..;
    fileset = fs.unions [
      ../crates
      ../Cargo.toml
      ../Cargo.lock
      ../stubs
      ../tools
      ../test
    ];
  };

  commonArgs = {
    inherit src;
    pname = "tix";
    version = baseVersion;
  };

  # Phase 1: Build only third-party dependencies (cached separately).
  # Rebuilds only when Cargo.toml or Cargo.lock changes.
  cargoArtifacts = craneLib.buildDepsOnly commonArgs;

  # Checks build with the `test` profile (opt-level 1) instead of crane's
  # default `release`, whose thin LTO + codegen-units=1 dominated CI time.
  # Debuginfo is dropped: CI never attaches a debugger.
  checkArgs = commonArgs // {
    CARGO_PROFILE = "test";
    CARGO_PROFILE_TEST_DEBUG = "0";
  };
  checkArtifacts = craneLib.buildDepsOnly checkArgs;

  # Languages `tix lsp` can highlight embedded code in (cargo features
  # `embedded-<lang>`). Without a grammar a language's regions are still
  # reported, for editor plugins to highlight.
  allGrammars = [
    "bash"
    "python"
    "lua"
    "fish"
  ];

  # The cli's cargo features for `grammars`.
  grammarFeatures =
    grammars: lib.concatStringsSep "," ([ "lsp" ] ++ map (g: "embedded-${g}") grammars);

  # Default grammars build the workspace as is; others build the cli with
  # only those features.
  grammarArgs =
    grammars:
    let
      unknown = lib.subtractLists allGrammars grammars;
      sorted = lib.sort lib.lessThan;
    in
    assert lib.assertMsg (
      unknown == [ ]
    ) "tix: unknown embeddedGrammars ${toString unknown}; known: ${toString allGrammars}";
    lib.optionalAttrs (sorted grammars != sorted allGrammars) {
      cargoExtraArgs = "--locked -p cli --no-default-features --features ${grammarFeatures grammars}";
    };

  # The default list, in any order, must build the workspace as is.
  defaultGrammarsBuildWorkspace =
    assert lib.assertMsg (
      grammarArgs (lib.reverseList allGrammars) == { }
    ) "tix: the default embeddedGrammars must not override the workspace build";
    true;

  # Phase 2: Build workspace crates, reusing pre-built deps.
  # Override with `tix.override { embeddedGrammars = [ "bash" ]; }`.
  mkBinary =
    {
      embeddedGrammars ? allGrammars,
    }:
    assert defaultGrammarsBuildWorkspace;
    craneLib.buildPackage (
      commonArgs
      // grammarArgs embeddedGrammars
      // {
        inherit cargoArtifacts;
        # Only the final binary carries the rev, so dependency builds stay cached
        # across commits. Read by `tix_lsp::VERSION`.
        version = fullVersion;
        TIX_VERSION = fullVersion;
        # Tests are run separately via rustTests (checks.tests) which has the
        # needed extra dependencies like nixfmt. Skip them here to avoid
        # duplicating test deps in the binary build.
        doCheck = false;

        # Ship support files for runtime stub generation. When tix runs outside
        # a dev shell, it finds these via its own store path.
        postInstall = ''
          mkdir -p $out/share/tix
          cp ${../stubs/lib.tix} $out/share/tix/lib.tix
          cp ${../nix/generate-stubs-runtime.nix} $out/share/tix/generate-stubs-runtime.nix
          cp ${../tools/extract-options.nix} $out/share/tix/extract-options.nix
        '';
      }
    );

  rustBin = lib.makeOverridable mkBinary { };

  # ==============================================================================
  # CI Checks — all reuse checkArtifacts so deps are compiled once
  # ==============================================================================

  rustFmt = craneLib.cargoFmt {
    inherit src;
    pname = "tix";
    version = baseVersion;
    # cargoFmt doesn't need compiled artifacts, just the source
  };

  rustClippy = craneLib.cargoClippy (
    checkArgs
    // {
      cargoArtifacts = checkArtifacts;
      cargoClippyExtraArgs = "-- -D warnings";
    }
  );

  # Unit tests, including the property-based (hegel) suites at an elevated
  # case count: lang_check/src/pbt, lsp/src/pbt*.rs, and the `hegel_tests`
  # modules. One derivation so the workspace compiles once.
  #
  # Integration tests (crates/*/tests/*.rs) are gated out with
  # `not kind(test)` because some of them need a real `nix` binary available
  # as a subprocess, which the nix build sandbox lacks. A separate GitHub
  # Actions job runs `kind(test)` via `nix develop`.
  rustTests = craneLib.cargoNextest (
    checkArgs
    // {
      cargoArtifacts = checkArtifacts;
      nativeBuildInputs = [
        pkgs.cargo-nextest
        pkgs.nixfmt
      ];
      cargoNextestExtraArgs = "-E 'not kind(test)' --failure-output immediate --success-output never";
      HEGEL_TEST_CASES = "10000";
      # Read by `every_code_is_documented`. Kept out of `src` so editing the
      # docs doesn't rebuild the binary (and the stubs built with it).
      TIX_DIAGNOSTIC_DOCS = ../docs/src/diagnostics;
    }
  );

  # The batch-only CLI (`--no-default-features`, no `tix lsp`) must keep
  # compiling and must not link the LSP stack.
  rustBatchOnly = craneLib.cargoClippy (
    checkArgs
    // {
      pname = "tix-batch-only";
      cargoArtifacts = checkArtifacts;
      cargoClippyExtraArgs = "-p cli --no-default-features -- -D warnings";
      postBuild = ''
        if cargo tree --offline -p cli --no-default-features -e normal | grep -E 'salsa|lsp-server|tix-lsp'; then
          echo "batch-only cli links the LSP stack" >&2
          exit 1
        fi
      '';
    }
  );

  # Builds with fewer grammars (`embeddedGrammars`) must keep compiling
  # without warnings: one clippy check per set, none and each alone.
  grammarSets = {
    none = [ ];
  }
  // lib.genAttrs allGrammars (g: [ g ]);
  grammarChecks = lib.mapAttrs' (
    name: grammars:
    lib.nameValuePair "grammars-${name}" (
      craneLib.cargoClippy (
        checkArgs
        // {
          pname = "tix-grammars-${name}";
          cargoArtifacts = checkArtifacts;
          cargoClippyExtraArgs = "-p cli --no-default-features --features ${grammarFeatures grammars} -- -D warnings";
        }
      )
    )
  ) grammarSets;

  # Full LSP golden responses over the `test/` fixtures. CI builds this for
  # every commit and cachix keeps it, so `dev golden-diff <rev>` fetches a
  # revision's responses instead of building it. Records only: the manifest
  # comparison runs in the integration-test job.
  rustGolden = craneLib.cargoNextest (
    checkArgs
    // {
      pname = "tix-golden";
      cargoArtifacts = checkArtifacts;
      nativeBuildInputs = [
        pkgs.cargo-nextest
        pkgs.nixfmt
      ];
      cargoNextestExtraArgs = "-p tix-lsp --test e2e_golden -E 'test(golden_fixtures)' --success-output never";
      UPDATE_GOLDEN = "1";
      GOLDEN_OUT = placeholder "out";
      doInstallCargoArtifacts = false;
    }
  );
in
{
  inherit rustPlatform;
  rust-shell = (
    rustVersion.override {
      extensions = [
        "rust-src"
        "rust-analyzer"
      ];
    }
  );
  binary = rustBin;
  checks = {
    fmt = rustFmt;
    clippy = rustClippy;
    tests = rustTests;
    golden = rustGolden;
    batch-only = rustBatchOnly;
    # The override users build, end to end.
    grammars-none-build = rustBin.override { embeddedGrammars = [ ]; };
  }
  // grammarChecks;
}
