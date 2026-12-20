-- tix for Neovim: starts `tix lsp` for Nix buffers, and highlights code
-- embedded in strings (bash in build phases, python in writers).
--
--   require("tix").setup({
--     cmd = { "tix", "lsp" },
--     -- "client": Neovim's tree-sitter parsers highlight embedded code
--     --   (needs the language's parser and highlights query).
--     -- "tokens": tix's semantic tokens do (no parser needed).
--     -- "off": embedded code is a plain string.
--     embedded_highlight = "client",
--     init_options = {}, -- further tix initializationOptions
--   })

local M = {}

local defaults = {
  cmd = { "tix", "lsp" },
  embedded_highlight = "client",
  init_options = {},
  root_markers = { "tix.toml", "flake.nix", ".git" },
}

M.config = vim.deepcopy(defaults)

local function start(buf)
  local config = M.config
  vim.lsp.start({
    name = "tix",
    cmd = config.cmd,
    root_dir = vim.fs.root(buf, config.root_markers),
    init_options = vim.tbl_extend("force", config.init_options, {
      embeddedHighlight = config.embedded_highlight,
    }),
  }, { bufnr = buf })
end

function M.setup(opts)
  M.config = vim.tbl_deep_extend("force", vim.deepcopy(defaults), opts or {})
  local group = vim.api.nvim_create_augroup("tix", { clear = true })

  vim.api.nvim_create_autocmd("FileType", {
    group = group,
    pattern = "nix",
    callback = function(args)
      start(args.buf)
    end,
  })

  if M.config.embedded_highlight == "client" then
    require("tix.embedded").attach(group)
  end
end

return M
