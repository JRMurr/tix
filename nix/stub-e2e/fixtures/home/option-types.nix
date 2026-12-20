# A dynamic select over every program reaches untyped placeholders.
{ config, lib, ... }:
let
  enabled = name: config.programs.${name}.enable && true;
in
{
  home.sessionVariables.GIT = lib.boolToString (enabled "git");
}
