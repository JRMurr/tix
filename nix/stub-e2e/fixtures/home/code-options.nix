# Options holding code are typed as its language (gen_stubs CODE_OPTIONS).
{ config, lib, ... }:
let
  bashInit = config.programs.bash.initExtra;
  zshInit = config.programs.zsh.initContent;
  fishInit = config.programs.fish.interactiveShellInit;
  luaConfig = config.programs.neovim.extraLuaConfig;
in
{
  inherit bashInit zshInit fishInit luaConfig;
  programs.fish.interactiveShellInit = lib.mkAfter ''
    set -gx EDITOR nvim
  '';
  programs.neovim.extraLuaConfig = ''
    vim.o.number = true
  '';
}
