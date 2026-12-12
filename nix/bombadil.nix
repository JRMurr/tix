{
  /**
    type: pkgs :: Pkgs
  */
  pkgs,
}:

let
  version = "0.8.1";

  # Prebuilt release binaries. Bombadil's flake can't be consumed as an input
  # (its crane source filtering fails pure evaluation) and building it from
  # source takes ~10 minutes.
  hashes = {
    x86_64-linux = "sha256-Wndv9Hv3QI3aOHir0TuOd1e98F7DpySfy5W5dkGBAj8=";
    aarch64-linux = "sha256-kpC0Q6orsXkYepNpdMkxTcADGbh8FA1t4PISfV5BBRw=";
    aarch64-darwin = "sha256-nsui6SRhLkA3AZdVgOH2G0yuHiwVIaqjpNZcL/2njYk=";
  };
  system = pkgs.stdenv.hostPlatform.system;

  bombadil = pkgs.runCommand "bombadil-${version}" { } ''
    install -Dm755 ${
      pkgs.fetchurl {
        url = "https://github.com/antithesishq/bombadil/releases/download/v${version}/bombadil-${system}";
        hash = hashes.${system} or (throw "bombadil: no release binary for ${system}");
      }
    } $out/bin/bombadil
  '';
in

# Property-based e2e test of the tix LSP inside Helix, driven by Bombadil.
# usage: tix-bombadil <tix-binary> [fixture-dir] [bombadil args...]
# See tools/bombadil/run.sh.
pkgs.writeShellApplication {
  name = "tix-bombadil";
  runtimeInputs = [
    bombadil
    pkgs.helix
    pkgs.coreutils
    pkgs.findutils
    pkgs.jq
  ];
  text = ''
    exec ${../tools/bombadil}/run.sh "$@"
  '';
}
