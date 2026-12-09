{
  crane,
  rev ? null,
}:
final: prev: {
  tix = (prev.callPackage ./rust.nix { inherit crane rev; }).binary;
}
