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
  lua = pkgs.writers.writeLua "hello" { } ''
    io.write(string.upper("hi"))
  '';
  fish = pkgs.writers.writeFish "hello" ''
    echo (math 1 + 2)
  '';
}
