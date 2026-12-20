# The tix VS Code extension (editors/vscode), installed the way
# `vscode-with-extensions` expects.
{ pkgs }:

let
  publisher = "tix";
  name = "tix";
  manifest = builtins.fromJSON (builtins.readFile ../editors/vscode/package.json);
in
pkgs.buildNpmPackage {
  pname = "vscode-extension-${publisher}-${name}";
  inherit (manifest) version;
  src = ../editors/vscode;
  npmDepsHash = "sha256-2zKHSVLdm5iOz7vzvMQfYvRwd3UvcAgASv/tUxnLw5g=";
  dontNpmBuild = true;

  installPhase = ''
    runHook preInstall
    dir=$out/share/vscode/extensions/${publisher}.${name}
    mkdir -p $dir
    cp -r package.json extension.js node_modules $dir/
    runHook postInstall
  '';

  passthru = {
    vscodeExtPublisher = publisher;
    vscodeExtName = name;
    vscodeExtUniqueId = "${publisher}.${name}";
  };
}
