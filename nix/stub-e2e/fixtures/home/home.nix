{
  config,
  lib,
  pkgs,
  ...
}:
{
  home.packages = [ pkgs.hello ];
  programs.bash.enable = true;
  home.sessionVariables.USER_NAME = config.home.username;
}
