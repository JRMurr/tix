// Run by VSCodium (--extensionTestsPath) with Nix IDE, not the tix
// extension, running `tix lsp` as its language server.

const assert = require("assert");
const { tokenAt, openFixture, tokensWith, inlayHints, screenshot, pass } = require("./common");

exports.run = async () => {
  const { uri, doc } = await openFixture();
  assert.strictEqual(doc.languageId, "nix");

  const { tokens } = await tokensWith(uri, doc, "make");
  for (const word of ["make", "print", "upper", "echo"]) {
    assert.strictEqual(tokenAt(tokens, doc, word).type, "function", word);
  }

  // The settings reach tix, and its settings pull doesn't undo them.
  assert.deepStrictEqual(await inlayHints(uri, doc), []);

  await screenshot("nix-ide");
  pass();
};
