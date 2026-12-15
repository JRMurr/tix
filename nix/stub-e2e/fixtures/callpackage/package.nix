# A typical callPackage file.
{
  lib,
  stdenv,
  fetchurl,
  python3Packages,
  writeText,
}:
stdenv.mkDerivation {
  pname = "demo";
  version = "1.0";
  src = fetchurl {
    url = "https://example.org/demo-1.0.tar.gz";
    hash = lib.fakeHash;
  };
  nativeBuildInputs = [ python3Packages.setuptools ];
  passthru.config = writeText "config.json" "{}";
  meta.license = lib.licenses.mit;
}
