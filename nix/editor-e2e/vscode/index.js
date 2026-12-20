// Run by VSCodium (--extensionTestsPath) with the tix extension under
// development: opens the fixture and checks what the editor gets from tix.

const assert = require("assert");
const vscode = require("vscode");
const { eventually, tokenAt, openFixture, tokensWith, inlayHints, screenshot, pass } = require("./common");

const EXTENSION = "tix.tix";

exports.run = async () => {
  const { uri, doc } = await openFixture();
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

  const { legend, tokens } = await tokensWith(uri, doc, "make");
  assert.ok(legend.tokenTypes.includes("embedded"), `legend: ${legend.tokenTypes}`);
  assert.strictEqual(tokenAt(tokens, doc, "make").type, "function");
  assert.strictEqual(tokenAt(tokens, doc, "print").type, "function");
  assert.strictEqual(tokenAt(tokens, doc, "upper").type, "function");
  assert.strictEqual(tokenAt(tokens, doc, "echo").type, "function");
  assert.strictEqual(tokenAt(tokens, doc, '"hello")').type, "string");

  // The settings reach tix, and its settings pull doesn't undo them.
  assert.deepStrictEqual(await inlayHints(uri, doc), []);

  await screenshot("tix-extension");
  pass();
};
