# `home.homeDirectory` is `types.path` with `apply = toString`; `xdg.configHome`
# too. A `types.path` option without `apply` holds paths or strings.
{ config, lib, ... }:
let
  relConfig = lib.removePrefix config.home.homeDirectory config.xdg.configHome;
  underHome = lib.hasPrefix "${config.home.homeDirectory}/" config.xdg.dataHome;
  certs = config.accounts.email.certificatesFile;
in
{
  home.sessionVariables.REL = relConfig;
  home.sessionVariables.UNDER = lib.boolToString underHome;
  home.sessionVariables.CERTS = if certs == null then "" else toString certs;
}
