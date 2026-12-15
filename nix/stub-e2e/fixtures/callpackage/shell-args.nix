# escapeShellArg(s) `toString` their arguments: derivations and paths work.
{ lib, writeText, ... }:
lib.escapeShellArgs [
  "--settings"
  (writeText "settings.json" "{}")
]
