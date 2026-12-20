# Code in strings, which editors highlight as bash and python.
{
  # type: pkgs :: Pkgs
  pkgs,
}:
{
  drv = pkgs.stdenv.mkDerivation {
    name = "demo";
    buildPhase = ''
      make -j4
    '';
  };
  py = pkgs.writers.writePython3 "hello" { } ''
    print("hello")
  '';
}
