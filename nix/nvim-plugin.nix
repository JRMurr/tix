# The tix Neovim plugin (editors/nvim).
{ pkgs }:

pkgs.vimUtils.buildVimPlugin {
  pname = "tix-nvim";
  version = "0.1.0";
  src = ../editors/nvim;
}
