# Editors driven against `tix lsp` in a NixOS VM: VSCodium with the tix
# extension, Neovim with the tix plugin. Each opens `project/package.nix`
# and checks the highlighting of its embedded bash and python.
{ pkgs, tix }:

let
  vscodeExtension = import ../vscode-extension.nix { inherit pkgs; };
  nvimPlugin = import ../nvim-plugin.nix { inherit pkgs; };

  # The plugin, with parsers and highlights queries for the embedded
  # languages (Neovim bundles lua's).
  nvimRuntime = pkgs.lib.concatStringsSep ":" [
    nvimPlugin
    "${pkgs.vimPlugins.nvim-treesitter}/runtime"
    pkgs.vimPlugins.nvim-treesitter-parsers.bash
    pkgs.vimPlugins.nvim-treesitter-parsers.python
    pkgs.vimPlugins.nvim-treesitter-parsers.fish
  ];

  # Headless Neovim runs `nvim/test.lua` with the plugin in `mode`.
  nvimTest =
    mode:
    pkgs.writeShellScript "tix-nvim-e2e-${mode}" ''
      set -eu
      work=$(mktemp -d)
      cp -r ${./project} "$work/project"
      chmod -R u+w "$work"

      export HOME="$work/home"
      export TIX_MODE=${mode}
      export TIX_BIN=${tix}/bin/tix
      export TIX_RTP=${nvimRuntime}
      export TIX_FIXTURE="$work/project/package.nix"
      export TIX_RESULT="$work/result"
      ${pkgs.neovim}/bin/nvim --headless --clean -u ${./nvim/test.lua}
      test "$(cat "$TIX_RESULT")" = ok
    '';

  # VSCodium runs the test in `vscode/index.js` with the extension under
  # development, and the server path in its settings.
  vscodeTest = pkgs.writeShellScript "tix-vscode-e2e" ''
    set -eu
    work=$(mktemp -d)
    cp -r ${./project} "$work/project"
    chmod -R u+w "$work"
    mkdir -p "$work/data/User"
    cat > "$work/data/User/settings.json" <<SETTINGS
    { "tix.server.path": "${tix}/bin/tix" }
    SETTINGS

    export HOME="$work/home"
    export TIX_FIXTURE="$work/project/package.nix"
    export TIX_RESULT="$work/result"
    ${pkgs.xvfb-run}/bin/xvfb-run -a ${pkgs.vscodium}/lib/vscode/codium \
      --no-sandbox --disable-gpu --disable-workspace-trust \
      --user-data-dir="$work/data" --extensions-dir="$work/extensions" \
      --extensionDevelopmentPath=${vscodeExtension}/share/vscode/extensions/tix.tix \
      --extensionTestsPath=${./vscode} \
      "$work/project"
    test "$(cat "$TIX_RESULT")" = ok
  '';

  vmTest =
    name: script:
    pkgs.testers.runNixOSTest {
      name = "tix-editor-${name}";
      nodes.machine = {
        virtualisation.memorySize = 3072;
        virtualisation.cores = 2;
      };
      testScript = ''
        machine.wait_for_unit("multi-user.target")
        machine.succeed("${script} >&2")
      '';
    };
in
{
  vscode = vmTest "vscode" vscodeTest;
  # Neovim highlights with its own parsers, from tix's regions.
  nvim-client = vmTest "nvim-client" (nvimTest "client");
  # Neovim shows tix's semantic tokens.
  nvim-tokens = vmTest "nvim-tokens" (nvimTest "tokens");
}
