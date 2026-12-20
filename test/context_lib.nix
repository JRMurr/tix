# Typed via tix.toml context: `lib` is the declared Lib.
{ lib, ... }:
let
  deps = [ { name = "zlib"; } { name = "openssl"; rename = "libssl"; } ];

  # `filter` narrows by its predicate: [a & t].
  renamed = map (d: d.rename) (lib.filter (d: d ? rename) deps);

  aliases = [ "ops@example.org" { address = "admin@example.org"; } ];
  addresses = map (a: a.address) (lib.filter (a: builtins.isAttrs a) aliases);

  # Declared literal types: mkIf's `_type: "if"`.
  service = lib.mkIf (renamed != [ ]) { enable = true; };
  overridden = lib.mkForce 8080;

  listing = lib.concatMapStringsSep ", " (d: d.name) deps;
  names = lib.mapAttrsToList (name: value: "${name}=${toString value}") { port = 80; };
in
{
  inherit renamed addresses service overridden listing names;
  first = lib.findFirst (d: d ? rename) null deps;
}
