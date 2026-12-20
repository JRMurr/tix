# Options of types the stub generator doesn't model (`strMatching`, removed
# options' placeholders) are not attrsets.
{ config, lib, ... }:
let
  enabled = name: config.programs.${name}.enable && true;
in
{
  system.build.kernelCmdline = lib.concatStringsSep " " config.boot.kernelParams;
  environment.etc.programs.text = lib.boolToString (enabled "git");
}
