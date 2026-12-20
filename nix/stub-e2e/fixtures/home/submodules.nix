# Submodule options are records: an attrsOf submodule's values keep their fields.
{ config, lib, ... }:
let
  work = config.accounts.calendar.accounts.work;
  primary = work.primary;
in
{
  home.sessionVariables.PRIMARY = lib.boolToString primary;
}
