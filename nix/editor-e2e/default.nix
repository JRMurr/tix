# Editors driven against `tix lsp` in a NixOS VM: VSCodium with the tix
# extension or with Nix IDE, Neovim with the tix plugin. Each opens
# `project/package.nix` and checks the highlighting of its embedded code.
# The VSCodium tests leave screenshots in the result's `shots/`.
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

  # VSCodium runs `test` (in ./vscode) under a display, with `extension`
  # under development and `settings`. Screenshots go to /tmp/shots.
  vscodeTest =
    {
      name,
      extension,
      settings,
      test,
    }:
    pkgs.writeShellScript "tix-vscode-e2e-${name}" ''
      set -eu
      work=$(mktemp -d)
      cp -r ${./project} "$work/project"
      chmod -R u+w "$work"
      mkdir -p "$work/data/User"
      cp ${pkgs.writeText "settings.json" (builtins.toJSON settings)} "$work/data/User/settings.json"

      export HOME="$work/home"
      export TIX_FIXTURE="$work/project/package.nix"
      export TIX_RESULT="$work/result"
      export TIX_SHOTS=/tmp/shots
      export TIX_IMPORT=${pkgs.imagemagick}/bin/import
      ${pkgs.xvfb-run}/bin/xvfb-run -a -s "-screen 0 1280x800x24" ${pkgs.vscodium}/lib/vscode/codium \
        --no-sandbox --disable-gpu --disable-workspace-trust \
        --user-data-dir="$work/data" --extensions-dir="$work/extensions" \
        --extensionDevelopmentPath=${extension} \
        --extensionTestsPath=${./vscode}/${test} \
        "$work/project"
      test "$(cat "$TIX_RESULT")" = ok
    '';

  tixExtension = vscodeTest {
    name = "tix";
    extension = "${vscodeExtension}/share/vscode/extensions/tix.tix";
    settings = {
      "tix.server.path" = "${tix}/bin/tix";
      "tix.initializationOptions".inlayHints.enable = false;
    };
    test = "index.js";
  };

  # Nix IDE, not the tix extension, running tix as its language server.
  nixIde = vscodeTest {
    name = "nix-ide";
    extension = "${pkgs.vscode-extensions.jnoortheen.nix-ide}/share/vscode/extensions/jnoortheen.nix-ide";
    settings = {
      "nix.enableLanguageServer" = true;
      "nix.serverPath" = [
        "${tix}/bin/tix"
        "lsp"
      ];
      "nix.serverSettings".tix.inlayHints.enable = false;
    };
    test = "nix-ide.js";
  };

  vmTest =
    name: script:
    pkgs.testers.runNixOSTest {
      name = "tix-editor-${name}";
      nodes.machine = {
        virtualisation.memorySize = 3072;
        virtualisation.cores = 2;
        fonts.enableDefaultPackages = true;
      };
      testScript = ''
        machine.wait_for_unit("multi-user.target")
        machine.succeed("${script} >&2")
        machine.succeed("mkdir -p /tmp/shots")
        machine.copy_from_machine("/tmp/shots")
      '';
    };
in
{
  vscode = vmTest "vscode" tixExtension;
  vscode-nix-ide = vmTest "vscode-nix-ide" nixIde;
  # Neovim highlights with its own parsers, from tix's regions.
  nvim-client = vmTest "nvim-client" (nvimTest "client");
  # Neovim shows tix's semantic tokens.
  nvim-tokens = vmTest "nvim-tokens" (nvimTest "tokens");
}
