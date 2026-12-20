{
  inputs = {
    nixpkgs.url = "github:nixos/nixpkgs/nixos-unstable";
    flake-utils.url = "github:numtide/flake-utils";
    rust-overlay = {
      url = "github:oxalica/rust-overlay";
      inputs.nixpkgs.follows = "nixpkgs";
    };
    crane.url = "github:ipetkov/crane";
    flake-compat = {
      url = "github:edolstra/flake-compat";
      flake = false;
    };
    home-manager = {
      url = "github:nix-community/home-manager";
      inputs.nixpkgs.follows = "nixpkgs";
    };
    nargs = {
      url = "github:JRMurr/nargs";
      inputs.nixpkgs.follows = "nixpkgs";
      inputs.crane.follows = "crane";
    };
  };

  outputs =
    {
      self,
      nixpkgs,
      flake-utils,
      rust-overlay,
      crane,
      home-manager,
      nargs,
      ...
    }:
    let
      # `dirtyShortRev` covers builds from an uncommitted tree.
      rev = self.shortRev or self.dirtyShortRev or null;
    in
    (
      flake-utils.lib.eachDefaultSystem (
        system:
        let

          overlays = [ (import rust-overlay) ];
          /**
            type: pkgs :: Pkgs
          */
          pkgs = import nixpkgs { inherit system overlays; };
          rustAttrs = import ./nix/rust.nix { inherit pkgs crane rev; };
          tix-lsp-dev = import ./nix/lsp-local.nix {
            inherit pkgs;
            profile = "debug";
            name = "tix-lsp-dev";
          };
          tix-lsp-release = import ./nix/lsp-local.nix {
            inherit pkgs;
            profile = "release";
          };
          tix-code = import ./nix/vscode.nix {
            inherit pkgs;
            serverPath = "${tix-with-stubs}/bin/tix";
            serverArgs = [ "lsp" ];
          };
          tix-code-dev = import ./nix/vscode.nix {
            inherit pkgs;
            serverPath = "${tix-lsp-dev}/bin/tix-lsp-dev";
            name = "tix-code-dev";
          };
          tix-code-release = import ./nix/vscode.nix {
            inherit pkgs;
            serverPath = "${tix-lsp-release}/bin/tix-lsp-release";
            name = "tix-code-release";
          };

          tix-bombadil = import ./nix/bombadil.nix { inherit pkgs; };

          tix-stubs = import ./nix/stubs.nix {
            inherit pkgs;
            home-manager = home-manager;
            tix = rustAttrs.binary;
          };

          scripts = import ./nix/scripts.nix {
            inherit pkgs;
            nixpkgs-src = nixpkgs.outPath;
          };

          # Wraps the tix binary so that @nixos and @home-manager context
          # references in tix.toml resolve to the fully-typed generated stubs
          # instead of the minimal compiled-in ones.
          stub-e2e = import ./nix/stub-e2e { inherit pkgs tix-with-stubs; };

          # Editors against tix lsp in a NixOS VM (needs kvm).
          editor-e2e = import ./nix/editor-e2e {
            inherit pkgs;
            tix = rustAttrs.binary;
          };

          tix-with-stubs = pkgs.symlinkJoin {
            name = "tix-with-stubs";
            paths = [ rustAttrs.binary ];
            nativeBuildInputs = [ pkgs.makeWrapper ];
            postBuild = ''
              wrapProgram $out/bin/tix \
                --set TIX_BUILTIN_STUBS "${tix-stubs}"
            '';
          };
        in
        {
          formatter = pkgs.nixfmt;

          devShells = {
            default = pkgs.mkShell {
              # `packages` (nativeBuildInputs) puts dev's share/ on XDG_DATA_DIRS,
              # which is how shells find its completions under direnv.
              packages = [
                (nargs.lib.mkCli pkgs {
                  name = "dev";
                  file = "commands.nix";
                })
              ];
              buildInputs = [
                rustAttrs.rust-shell
                (pkgs.cargo-tarpaulin.override ({ rustPlatform = rustAttrs.rustPlatform; }))
                pkgs.cargo-nextest
                tix-lsp-dev
                scripts.tixc
                scripts.nixpkgs-test

                # needed by LSP textDocument/formatting, which shells out
                pkgs.nixfmt

                # common
                pkgs.mdbook
                pkgs.mdbook-mermaid
              ];

              # tix stubs for commands.nix, pinned to the locked nargs (see tix.toml).
              shellHook = ''
                mkdir -p .nargs
                ln -sfn ${nargs}/nargs.tix .nargs/nargs.tix
              '';
            };
          };
          packages = {
            default = rustAttrs.binary;
            rust-bin = rustAttrs.binary;
            stubs = tix-stubs;
            with-stubs = tix-with-stubs;
            stub-e2e-report = stub-e2e.report;
            vscode-extension = import ./nix/vscode-extension.nix { inherit pkgs; };
            nvim-plugin = import ./nix/nvim-plugin.nix { inherit pkgs; };
            inherit
              tix-code
              tix-code-dev
              tix-code-release
              tix-bombadil
              ;
            inherit (scripts) tixc nixpkgs-test;
            docs = pkgs.stdenv.mkDerivation {
              name = "tix-docs";
              src = ./docs;
              nativeBuildInputs = [
                pkgs.mdbook
                pkgs.mdbook-mermaid
              ];
              buildPhase = ''
                mdbook-mermaid install .
                mdbook build -d $out
              '';
              dontInstall = true;
            };
            # rust-docker = rustAttrs.docker;
          };

          checks = rustAttrs.checks // {
            stub-e2e = stub-e2e.check;
            editor-vscode = editor-e2e.vscode;
            editor-vscode-nix-ide = editor-e2e.vscode-nix-ide;
            editor-nvim-client = editor-e2e.nvim-client;
            editor-nvim-tokens = editor-e2e.nvim-tokens;

            # Verify the with-stubs wrapper (TIX_BUILTIN_STUBS baked in via
            # makeWrapper) can type-check files that use @nixos and
            # @home-manager contexts end-to-end.
            with-stubs =
              pkgs.runCommand "tix-check-with-stubs"
                {
                  nativeBuildInputs = [ tix-with-stubs ];
                }
                ''
                  cp -r ${./test} test_files
                  chmod -R u+w test_files

                  # Test @nixos context: test/tix.toml maps nixos_module.nix to @nixos
                  tix inspect test_files/nixos_module.nix --config test_files/tix.toml

                  # Test @home-manager context: nixos_fixture/tix.toml maps home/*.nix to @home-manager
                  tix inspect test_files/nixos_fixture/home/shell.nix \
                    --config test_files/nixos_fixture/tix.toml

                  touch $out
                '';

            # Verify the runtime stub generation pipeline:
            #   extract-options.nix produces pos fields (declarationPositions)
            #   → tix gen-stubs emits @source annotations
            #   → generated .tix files parse successfully
            stub-generation =
              let
                stubs = tix-stubs;
              in
              pkgs.runCommand "tix-check-stub-generation"
                {
                  nativeBuildInputs = [
                    tix-with-stubs
                    pkgs.jq
                  ];
                }
                ''
                  echo "=== Checking generated stubs exist ==="
                  for f in nixos.tix home-manager.tix pkgs.tix lib.tix; do
                    test -f ${stubs}/$f || { echo "FAIL: $f missing"; exit 1; }
                    echo "  $f exists ($(wc -l < ${stubs}/$f) lines)"
                  done

                  echo "=== Checking @source annotations ==="
                  for f in nixos.tix home-manager.tix pkgs.tix lib.tix; do
                    count=$(grep -c '@source' ${stubs}/$f || true)
                    echo "  $f: $count @source annotations"
                  done

                  # NixOS options should have many @source annotations from
                  # declarationPositions. Fail if fewer than 1000 — that would
                  # indicate the extraction regressed.
                  nixos_count=$(grep -c '@source' ${stubs}/nixos.tix || true)
                  if [ "$nixos_count" -lt 1000 ]; then
                    echo "FAIL: nixos.tix has only $nixos_count @source annotations (expected >= 1000)"
                    exit 1
                  fi

                  # pkgs should have @source from unsafeGetAttrPos + meta.position fallback
                  pkgs_count=$(grep -c '@source' ${stubs}/pkgs.tix || true)
                  if [ "$pkgs_count" -lt 1000 ]; then
                    echo "FAIL: pkgs.tix has only $pkgs_count @source annotations (expected >= 1000)"
                    exit 1
                  fi

                  # lib.tix @source comes from noogle data
                  lib_count=$(grep -c '@source' ${stubs}/lib.tix || true)
                  if [ "$lib_count" -lt 100 ]; then
                    echo "FAIL: lib.tix has only $lib_count @source annotations (expected >= 100)"
                    exit 1
                  fi

                  echo "=== Checking generated stubs parse ==="
                  # An empty file is a Nix syntax error; check a trivial one.
                  echo null > trivial.nix
                  for f in nixos.tix pkgs.tix lib.tix; do
                    tix inspect --no-default-stubs --stubs ${stubs}/$f trivial.nix \
                      || { echo "FAIL: $f failed to parse"; exit 1; }
                    echo "  $f parses OK"
                  done

                  echo "=== All stub generation checks passed ==="
                  touch $out
                '';
          };

        }
      )
      // {

        # Exposed as a plain string attribute so scripts can resolve the
        # pinned nixpkgs source via `nix eval --raw .#nixpkgs-src`.
        # Kept outside `packages` because it's not a derivation and
        # `nix flake check` rejects non-derivation package outputs.
        nixpkgs-src = nixpkgs.outPath;

        overlays = {
          # compose with rust-overlay so the nix build wokred
          # TODO: see if we can do the build without the rust overlay
          default = nixpkgs.lib.composeExtensions self.overlays.rust-overlay self.overlays.tix;

          rust-overlay = (import rust-overlay);

          tix = import ./nix/overlay.nix { inherit crane rev; };
        };
      }
    );
}
