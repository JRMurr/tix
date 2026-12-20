// Starts `tix lsp` for Nix files. Its semantic tokens highlight code embedded
// in strings (`tix/embeddedRegions`); the `embedded` token type maps to
// `meta.embedded`, which themes show as code rather than as the string.

const vscode = require("vscode");
const { LanguageClient } = require("vscode-languageclient/node");

const SECTION = "tix";

let client;

function initializationOptions(config) {
  return {
    ...config.get("initializationOptions"),
    embeddedHighlight: config.get("embeddedHighlight"),
  };
}

function createClient() {
  const config = vscode.workspace.getConfiguration(SECTION);
  const server = {
    command: config.get("server.path"),
    args: config.get("server.args"),
  };
  return new LanguageClient(
    SECTION,
    "Tix",
    { run: server, debug: server },
    {
      documentSelector: [{ scheme: "file", language: "nix" }],
      initializationOptions: initializationOptions(config),
    },
  );
}

async function activate(context) {
  client = createClient();
  await client.start();

  context.subscriptions.push(
    vscode.commands.registerCommand("tix.restartServer", async () => {
      await client.stop();
      client = createClient();
      await client.start();
    }),
  );

  // For tests and other extensions: the running client.
  return {
    get client() {
      return client;
    },
  };
}

function deactivate() {
  return client?.stop();
}

module.exports = { activate, deactivate };
