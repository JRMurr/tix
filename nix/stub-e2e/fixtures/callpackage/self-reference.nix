# nixpkgs' package-set self-references (`pkgs`, `buildPackages`, ...) are
# the whole package set.
{
  pkgs,
  buildPackages,
  enable ? true,
}:
{
  inherit enable;
  id = pkgs.lib.id 1;
  hello = pkgs.hello;
  buildHello = buildPackages.hello;
}
