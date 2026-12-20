# Builders whose string arguments hold code: their curated stub types (in
# lib.tix) aren't shadowed by the generated ones.
{
  stdenv,
  writeShellScript,
  writers,
  runCommand,
}:
{
  drv = stdenv.mkDerivation {
    name = "demo";
    buildPhase = "make";
  };
  script = writeShellScript "hello" "echo hello";
  python = writers.writePython3 "hello" { } "print('hello')";
  report = runCommand "report" { } "touch $out";
}
