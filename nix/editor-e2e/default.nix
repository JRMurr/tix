# Editors driven against `tix lsp` in a NixOS VM: VSCodium with the tix
# extension, Neovim with the tix plugin. Each opens `project/package.nix`
# and checks the highlighting of its embedded bash and python.
{ pkgs, tix }:

let
  vscodeExtension = import ../vscode-extension.nix { inherit pkgs; };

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
in
{
  vscode = pkgs.testers.runNixOSTest {
    name = "tix-editor-vscode";
    nodes.machine = {
      virtualisation.memorySize = 3072;
      virtualisation.cores = 2;
    };
    testScript = ''
      machine.wait_for_unit("multi-user.target")
      machine.succeed("${vscodeTest} >&2")
    '';
  };
}
