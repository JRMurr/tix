# Options holding code are typed as its language (gen_stubs CODE_OPTIONS),
# so editors highlight the strings set there.
{ config, ... }:
let
  serviceScript = config.systemd.services.sshd.preStart;
  shellInit = config.environment.interactiveShellInit;
  fishInit = config.programs.fish.interactiveShellInit;
  firewall = config.networking.firewall.extraCommands;
in
{
  systemd.services.hello.script = ''
    echo hello
  '';
  inherit serviceScript shellInit fishInit firewall;
}
