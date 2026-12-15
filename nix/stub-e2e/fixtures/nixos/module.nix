{
  config,
  lib,
  pkgs,
  ...
}:
{
  config = lib.mkIf config.services.openssh.enable {
    environment.systemPackages = [ pkgs.hello ];
    networking.firewall.allowedTCPPorts = [ 22 ];
  };
}
