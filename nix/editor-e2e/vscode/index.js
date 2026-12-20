// Run by VSCodium (--extensionTestsPath) with the tix extension under
// development: opens the fixture and checks what the editor gets from tix.

const assert = require("assert");
const fs = require("fs");
const vscode = require("vscode");

const EXTENSION = "tix.tix";
const ATTEMPTS = 60;
const DELAY_MS = 1000;

const sleep = (ms) => new Promise((resolve) => setTimeout(resolve, ms));

/** `fetch()` once `done` accepts its result. */
async function eventually(fetch, done) {
  let last;
  for (let i = 0; i < ATTEMPTS; i++) {
    last = await fetch();
    if (done(last)) return last;
    await sleep(DELAY_MS);
  }
  throw new Error(`gave up waiting; last: ${JSON.stringify(last)}`);
}

/** Semantic tokens as { line, char, length, type }. */
function decode(tokens, legend) {
  const out = [];
  let line = 0;
  let char = 0;
  const data = tokens.data;
  for (let i = 0; i < data.length; i += 5) {
    line += data[i];
    char = data[i] === 0 ? char + data[i + 1] : data[i + 1];
    out.push({ line, char, length: data[i + 2], type: legend.tokenTypes[data[i + 3]] });
  }
  return out;
}

function tokenAt(tokens, doc, word) {
  const pos = doc.positionAt(doc.getText().indexOf(word));
  return tokens.find((t) => t.line === pos.line && t.char === pos.character);
}

exports.run = async () => {
  const uri = vscode.Uri.file(process.env.TIX_FIXTURE);
  const doc = await vscode.workspace.openTextDocument(uri);
  await vscode.window.showTextDocument(doc);
  assert.strictEqual(doc.languageId, "nix");

  const api = await vscode.extensions.getExtension(EXTENSION).activate();
  const regions = await eventually(
    () =>
      api.client.sendRequest("tix/embeddedRegions", {
        textDocument: { uri: uri.toString() },
      }),
    (r) => Array.isArray(r) && r.length === 4,
  );
  assert.deepStrictEqual(
    regions.map((r) => r.lang),
    ["bash", "python", "lua", "fish"],
  );

  const legend = await vscode.commands.executeCommand(
    "vscode.provideDocumentSemanticTokensLegend",
    uri,
  );
  assert.ok(legend.tokenTypes.includes("embedded"), `legend: ${legend.tokenTypes}`);

  const tokens = await eventually(
    async () =>
      decode(
        await vscode.commands.executeCommand("vscode.provideDocumentSemanticTokens", uri),
        legend,
      ),
    (t) => tokenAt(t, doc, "make") !== undefined,
  );
  assert.strictEqual(tokenAt(tokens, doc, "make").type, "function");
  assert.strictEqual(tokenAt(tokens, doc, "print").type, "function");
  assert.strictEqual(tokenAt(tokens, doc, "upper").type, "function");
  assert.strictEqual(tokenAt(tokens, doc, "echo").type, "function");
  assert.strictEqual(tokenAt(tokens, doc, '"hello")').type, "string");

  fs.writeFileSync(process.env.TIX_RESULT, "ok\n");
};
