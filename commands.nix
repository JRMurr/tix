# Dev commands, run with `dev <command> [args]` (see github.com/JRMurr/nargs).
# Toolchain commands (cargo, nix) come from the dev shell's PATH.
{
  inputs,
  pkgs,
  command,
  ...
}:
let
  stubsDir = "stubs/generated";
  nixpkgsSrc = "nixpkgs=${inputs.nixpkgs}";

  # `kind` is nixos | home-manager | pkgs.
  genStubs = kind: ''
    mkdir -p ${stubsDir}
    cargo run --bin tix -- stubs generate ${kind} ${if kind == "pkgs" then "" else "--descriptions"} \
      --source-root ${nixpkgsSrc} \
      -o ${stubsDir}/${kind}.tix "$@"
  '';

  # `kind` is nixos | home-manager; `selector` is --hostname | --username.
  genStubsFlake = kind: selector: ''
    mkdir -p ${stubsDir}
    flake=''${1:?usage: <flake> [name]}
    name=''${2:-}
    cargo run --bin tix -- stubs generate ${kind} --descriptions --flake "$flake" \
      ''${name:+${selector} "$name"} \
      --source-root ${nixpkgsSrc} \
      -o ${stubsDir}/${kind}.tix
  '';

  code = profile: flag: ''
    cargo build ${flag}
    nix run .#tix-code-${profile} -- "''${1:-test/nixos_fixture}"
  '';
in
{
  build = command "build" { } ''cargo build "$@"'' // {
    release = command "build-release" { } ''cargo build --release "$@"'';
  };

  test = command "test" { } ''cargo test "$@"'' // {
    crate = command "test-crate" { } ''cargo test --package "''${1:?usage: <crate>}"'';
    pbt = command "pbt" { } ''./scripts/pbt.sh "''${1:-50000}"'';
  };

  fmt = command "fmt" { } ''cargo fmt "$@"'';
  clippy = command "clippy" { } ''cargo clippy "$@"'';

  gen-stubs =
    command "gen-stubs" { } ''
      ${genStubs "nixos"}
      ${genStubs "home-manager"}
      ${genStubs "pkgs"}
    ''
    // {
      nixos = command "gen-stubs-nixos" { } (genStubs "nixos") // {
        flake = command "gen-stubs-nixos-flake" { } (genStubsFlake "nixos" "--hostname");
      };
      home-manager = command "gen-stubs-home-manager" { } (genStubs "home-manager") // {
        flake = command "gen-stubs-hm-flake" { } (genStubsFlake "home-manager" "--username");
      };
      pkgs = command "gen-stubs-pkgs" { } (genStubs "pkgs");

      # The compiled-in @nixos and @home-manager stubs (stubs/contexts), from
      # the locked inputs.
      context = command "gen-stubs-context" { } ''
        cargo run --bin tix -- stubs generate nixos \
          --nixpkgs ${inputs.nixpkgs} \
          -o stubs/contexts/nixos.tix
        cargo run --bin tix -- stubs generate home-manager \
          --nixpkgs ${inputs.nixpkgs} --home-manager ${inputs.home-manager} \
          -o stubs/contexts/home-manager.tix
      '';
    };

  code = command "code" { } (code "dev" "") // {
    release = command "code-release" { } (code "release" "--release");
  };

  # Bombadil drives Helix + `tix lsp` with random edits; see tools/bombadil.
  # usage: dev bombadil [fixture-dir] [bombadil args...]
  bombadil = command "bombadil" { } ''
    cargo build
    mkdir -p target/bombadil
    TIX_BOMBADIL_TRACE="''${TIX_BOMBADIL_TRACE:-target/bombadil/trace.json}" \
      ${import ./nix/bombadil.nix { inherit pkgs; }}/bin/tix-bombadil target/debug/tix "$@"
  '';

  # Generated stubs at ./.stubs, used by the LSP e2e test on real stubs.
  stubs = command "stubs" { } ''nix build .#stubs -o .stubs "$@"'';

  # Rewrite nix/stub-e2e/expected.txt from the fixtures checked against the
  # generated stubs; review the change with `jj diff`.
  stub-e2e = command "stub-e2e" { } ''
    cp "$(nix build --no-link --print-out-paths .#stub-e2e-report)" nix/stub-e2e/expected.txt
    chmod u+w nix/stub-e2e/expected.txt
  '';

  # Diff the LSP golden responses of the working tree against a revision's
  # (default HEAD). The revision's come from `checks.golden`, which cachix has
  # for anything CI built.
  # usage: dev golden-diff [rev]
  golden-diff = command "golden-diff" { } ''
    rev=$(git rev-parse "''${1:-HEAD}")
    system=$(nix eval --raw --impure --expr builtins.currentSystem)
    old=$(nix build --no-link --print-out-paths "git+file://$PWD?rev=$rev#checks.$system.golden")

    new=$PWD/target/golden-new
    GOLDEN_OUT="$new" cargo nextest run -p tix-lsp --test e2e_golden -E 'test(golden_fixtures)' \
      --success-output never --failure-output never >/dev/null 2>&1 || true

    git diff --no-index --stat "$old/fixtures" "$new/fixtures" || true
    git diff --no-index "$old/fixtures" "$new/fixtures" || true
  '';

  # `tix lsp` memory on nixpkgs files (default: a fixed set ending in
  # all-packages.nix), optionally against a base revision built in a worktree.
  # usage: dev lsp-mem [--base REV] [file...]
  lsp-mem =
    command "lsp-mem"
      {
        description = "Measure tix lsp memory on nixpkgs files";
        flags.base.description = "also measure this revision, built in a worktree";
      }
      (
        { flags, ... }:
        ''
          measure() {
            echo "== $1"
            ${pkgs.python3}/bin/python3 -I scripts/lsp-mem.py "$2" ${inputs.nixpkgs} "''${@:3}"
          }

          base=${flags.base}
          if [ -n "$base" ]; then
            rev=$(git rev-parse "$base")
            tree=$PWD/target/lsp-mem/tree
            target=$PWD/target/lsp-mem/target
            git worktree add --detach "$tree" "$rev" >/dev/null
            trap 'git worktree remove --force "$tree"' EXIT
            (cd "$tree" && CARGO_TARGET_DIR=$target cargo build --release --bin tix)
            measure "base $base" "$target/release/tix" "$@"
          fi

          cargo build --release --bin tix
          measure "working tree" target/release/tix "$@"
        ''
      );

  # Diagnostics/inlay latency and RSS of `tix lsp` on a generated project
  # calling generic mapped-type helpers, against the same with plain ones.
  # usage: dev lsp-stress [--files N] [--calls M]
  lsp-stress =
    command "lsp-stress" { description = "Compare tix lsp cost of mapped vs plain helpers"; }
      ''
        cargo build --release --bin tix
        ${pkgs.python3}/bin/python3 -I scripts/lsp-stress.py target/release/tix "$@"
      '';

  docs = command "docs" { } ''
    cd docs
    ${pkgs.mdbook-mermaid}/bin/mdbook-mermaid install .
    ${pkgs.mdbook}/bin/mdbook serve "$@"
  '';
}
