-- Client-side highlighting of embedded code: `tix/embeddedRegions` gives
-- each region's language and decoded text, mapped to the source. The text
-- is parsed with Neovim's parser for the language (holes stand in as an
-- identifier), and each capture is placed back on the source as an extmark.

local M = {}

local METHOD = "tix/embeddedRegions"
local NAMESPACE = vim.api.nvim_create_namespace("tix.embedded")
-- Above tree-sitter (100) and semantic tokens (125).
local PRIORITY = 130
local DEBOUNCE_MS = 200
-- Stands in for an interpolation: an identifier in every language.
local HOLE_PLACEHOLDER = "__tix__"

M.namespace = NAMESPACE

--- Byte position of an LSP (UTF-16) position in `buf`.
local function byte_pos(buf, pos)
  local line = vim.api.nvim_buf_get_lines(buf, pos.line, pos.line + 1, false)[1] or ""
  local ok, col = pcall(vim.str_byteindex, line, "utf-16", pos.character, false)
  return pos.line, ok and col or #line
end

--- The text of `range` in `buf`.
local function source_text(buf, range)
  local sl, sc = byte_pos(buf, range.start)
  local el, ec = byte_pos(buf, range["end"])
  return table.concat(vim.api.nvim_buf_get_text(buf, sl, sc, el, ec, {}), "\n"), sl, sc, el, ec
end

--- The region's virtual document and where its pieces are in the source:
--- segments { from, to (virtual bytes), verbatim, line, col, end_line, end_col }.
local function virtual_doc(buf, region)
  local text = {}
  local segments = {}
  local len = 0

  local pieces = {}
  for _, part in ipairs(region.parts) do
    table.insert(pieces, { range = part.range, text = part.text })
  end
  for _, hole in ipairs(region.holes) do
    table.insert(pieces, { range = hole, hole = true })
  end
  table.sort(pieces, function(a, b)
    local x, y = a.range.start, b.range.start
    return x.line < y.line or (x.line == y.line and x.character < y.character)
  end)

  for _, piece in ipairs(pieces) do
    local chunk = piece.hole and HOLE_PLACEHOLDER or piece.text
    table.insert(text, chunk)
    if not piece.hole then
      local src, sl, sc, el, ec = source_text(buf, piece.range)
      table.insert(segments, {
        from = len,
        to = len + #chunk,
        verbatim = src == piece.text,
        line = sl,
        col = sc,
        end_line = el,
        end_col = ec,
      })
    end
    len = len + #chunk
  end

  return table.concat(text), segments
end

--- Source position of virtual byte `offset` inside a verbatim segment.
local function locate(seg, doc, offset)
  local line, col = seg.line, seg.col
  for i = seg.from + 1, offset do
    if doc:sub(i, i) == "\n" then
      line, col = line + 1, 0
    else
      col = col + 1
    end
  end
  return line, col
end

--- Source spans { line, col, end_line, end_col } under virtual [from, to).
local function source_spans(segments, doc, from, to)
  local spans = {}
  for _, seg in ipairs(segments) do
    local s, e = math.max(from, seg.from), math.min(to, seg.to)
    if s < e then
      if seg.verbatim then
        local l, c = locate(seg, doc, s)
        local el, ec = locate(seg, doc, e)
        table.insert(spans, { l, c, el, ec })
      else
        table.insert(spans, { seg.line, seg.col, seg.end_line, seg.end_col })
      end
    end
  end
  return spans
end

local function highlight_region(buf, region)
  local lang = vim.treesitter.language.get_lang(region.lang) or region.lang
  if not pcall(vim.treesitter.language.add, lang) then
    return
  end
  local query = vim.treesitter.query.get(lang, "highlights")
  if not query then
    return
  end

  local doc, segments = virtual_doc(buf, region)
  local parser = vim.treesitter.get_string_parser(doc, lang)
  local tree = parser:parse()[1]
  if not tree then
    return
  end

  for id, node in query:iter_captures(tree:root(), doc, 0, -1) do
    local name = query.captures[id]
    if name:sub(1, 1) ~= "_" and name ~= "spell" then
      local _, _, from, _, _, to = node:range(true)
      for _, span in ipairs(source_spans(segments, doc, from, to)) do
        pcall(vim.api.nvim_buf_set_extmark, buf, NAMESPACE, span[1], span[2], {
          end_row = span[3],
          end_col = span[4],
          hl_group = "@" .. name .. "." .. lang,
          priority = PRIORITY,
        })
      end
    end
  end
end

--- Ask the server for `buf`'s regions and highlight them.
function M.refresh(buf, client)
  local params = { textDocument = vim.lsp.util.make_text_document_params(buf) }
  local tick = vim.api.nvim_buf_get_changedtick(buf)
  client:request(METHOD, params, function(err, regions)
    if err or not vim.api.nvim_buf_is_valid(buf) then
      return
    end
    -- An edit came in meanwhile: its own refresh follows.
    if vim.api.nvim_buf_get_changedtick(buf) ~= tick then
      return
    end
    vim.api.nvim_buf_clear_namespace(buf, NAMESPACE, 0, -1)
    for _, region in ipairs(regions or {}) do
      highlight_region(buf, region)
    end
  end, buf)
end

function M.attach(group)
  vim.api.nvim_create_autocmd("LspAttach", {
    group = group,
    callback = function(args)
      local client = vim.lsp.get_client_by_id(args.data.client_id)
      if not client or client.name ~= "tix" then
        return
      end
      local buf = args.buf
      local timer = vim.uv.new_timer()
      local function schedule()
        timer:stop()
        timer:start(DEBOUNCE_MS, 0, vim.schedule_wrap(function()
          if vim.api.nvim_buf_is_valid(buf) then
            M.refresh(buf, client)
          end
        end))
      end

      M.refresh(buf, client)
      vim.api.nvim_create_autocmd({ "TextChanged", "TextChangedI" }, {
        group = group,
        buffer = buf,
        callback = schedule,
      })
      vim.api.nvim_create_autocmd("BufWipeout", {
        group = group,
        buffer = buf,
        once = true,
        callback = function()
          timer:close()
        end,
      })
    end,
  })
end

return M
