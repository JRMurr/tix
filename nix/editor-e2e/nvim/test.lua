-- nvim --headless --clean -u test.lua: opens the fixture with the tix
-- plugin in TIX_MODE ("client" or "tokens") and checks that a call in each
-- embedded language is highlighted as a function.

local env = vim.env
for _, dir in ipairs(vim.split(env.TIX_RTP, ":", { trimempty = true })) do
  vim.opt.rtp:append(dir)
end

local TIMEOUT_MS = 60000
local mode = env.TIX_MODE

local function fail(msg)
  io.stderr:write("FAIL: " .. msg .. "\n")
  vim.cmd("cquit 1")
end

require("tix").setup({ cmd = { env.TIX_BIN, "lsp" }, embedded_highlight = mode })
-- `-u` runs before Neovim turns on filetype detection.
vim.cmd("filetype on")
vim.cmd.edit(env.TIX_FIXTURE)
local buf = vim.api.nvim_get_current_buf()

--- 0-based row and byte column of `word`'s first occurrence.
local function pos_of(word)
  for i, line in ipairs(vim.api.nvim_buf_get_lines(buf, 0, -1, false)) do
    local col = line:find(word, 1, true)
    if col then
      return i - 1, col - 1
    end
  end
  fail("no " .. word)
end

--- Highlight groups at `word`, from the plugin's extmarks or the server's
--- semantic tokens.
local function groups_at(word)
  local row, col = pos_of(word)
  local groups = {}
  if mode == "client" then
    local ns = require("tix.embedded").namespace
    local marks = vim.api.nvim_buf_get_extmarks(buf, ns, { row, 0 }, { row, -1 }, { details = true })
    for _, m in ipairs(marks) do
      local d = m[4]
      if m[3] <= col and col < d.end_col then
        table.insert(groups, d.hl_group)
      end
    end
  else
    for _, tok in ipairs(vim.lsp.semantic_tokens.get_at_pos(buf, row, col) or {}) do
      table.insert(groups, "@lsp.type." .. tok.type)
    end
  end
  return groups
end

local function has_function(word)
  for _, group in ipairs(groups_at(word)) do
    if group:match("^@function") or group == "@lsp.type.function" then
      return true
    end
  end
  return false
end

-- A command or call in each language: bash, python, lua, fish.
local FUNCTIONS = { "make", "print", "upper", "echo" }

local ready = vim.wait(TIMEOUT_MS, function()
  return vim.iter(FUNCTIONS):all(has_function)
end, 200)
if not ready then
  local found = {}
  for _, word in ipairs(FUNCTIONS) do
    found[word] = groups_at(word)
  end
  fail("not highlighted: " .. vim.inspect(found))
end

-- The Nix around the code is not embedded: `name` gets no embedded group.
for _, group in ipairs(groups_at("name =")) do
  if group:match("%.bash$") or group:match("%.python$") then
    fail("name highlighted as " .. group)
  end
end

local out = io.open(env.TIX_RESULT, "w")
out:write("ok\n")
out:close()
vim.cmd("qall!")
