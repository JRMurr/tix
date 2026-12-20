// Run by VSCodium (--extensionTestsPath) with Nix IDE running `tix lsp`:
// opens the fixture and checks what the editor gets from tix.

const assert = require("assert");
const fs = require("fs");
const path = require("path");
const { execFileSync } = require("child_process");
const vscode = require("vscode");

const ATTEMPTS = 60;
const DELAY_MS = 1000;
const SETTLE_MS = 3000;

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

/** The fixture, opened in an editor. */
async function openFixture() {
  const uri = vscode.Uri.file(process.env.TIX_FIXTURE);
  const doc = await vscode.workspace.openTextDocument(uri);
  await vscode.window.showTextDocument(doc);
  return { uri, doc };
}

/** The editor's semantic tokens, once they include `word`. */
async function tokensWith(uri, doc, word) {
  const legend = await eventually(
    () => vscode.commands.executeCommand("vscode.provideDocumentSemanticTokensLegend", uri),
    (l) => l !== undefined,
  );
  const tokens = await eventually(
    async () =>
      decode(
        await vscode.commands.executeCommand("vscode.provideDocumentSemanticTokens", uri),
        legend,
      ),
    (t) => tokenAt(t, doc, word) !== undefined,
  );
  return { legend, tokens };
}

/** The fixture's inlay hints. The test turns them off in settings. */
async function inlayHints(uri, doc) {
  return vscode.commands.executeCommand(
    "vscode.executeInlayHintProvider",
    uri,
    new vscode.Range(0, 0, doc.lineCount, 0),
  );
}

/** A screenshot of the display, once the tokens are drawn. */
async function screenshot(name) {
  await sleep(SETTLE_MS);
  fs.mkdirSync(process.env.TIX_SHOTS, { recursive: true });
  execFileSync(process.env.TIX_IMPORT, ["-window", "root", path.join(process.env.TIX_SHOTS, `${name}.png`)]);
}

function pass() {
  fs.writeFileSync(process.env.TIX_RESULT, "ok\n");
}

exports.run = async () => {
  const { uri, doc } = await openFixture();
  assert.strictEqual(doc.languageId, "nix");

  const { tokens } = await tokensWith(uri, doc, "make");
  for (const word of ["make", "print", "upper", "echo"]) {
    assert.strictEqual(tokenAt(tokens, doc, word).type, "function", word);
  }
  assert.strictEqual(tokenAt(tokens, doc, '"hello")').type, "string");

  // Nix IDE's `nix.serverSettings.tix` reaches tix.
  assert.deepStrictEqual(await inlayHints(uri, doc), []);

  await screenshot("vscode");
  pass();
};
