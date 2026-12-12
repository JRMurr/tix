"""Measure `tix lsp` memory on real nixpkgs files.

Opens each file in turn, waits for its diagnostics, times an inlay-hint
request over the whole file, and prints the server's current and peak RSS.
Run through `dev lsp-mem`. `scripts/lsp-stress.py` reuses `Server`.

usage: lsp-mem.py TIX NIXPKGS [FILE...]
"""

import argparse
import json
import os
import subprocess
import threading
import time

# Small to large; all-packages.nix dominates the peak.
DEFAULT_FILES = [
    "lib/types.nix",
    "lib/attrsets.nix",
    "nixos/modules/services/web-servers/nginx/default.nix",
    "nixos/modules/system/boot/systemd.nix",
    "nixos/lib/eval-config.nix",
    "pkgs/stdenv/generic/make-derivation.nix",
    "pkgs/top-level/all-packages.nix",
]

DIAGNOSTICS_TIMEOUT_SECS = 240
# Below this, request ids are free for the handshake.
FIRST_REQUEST_ID = 100
SETTLE_SECS = 3
KIB_PER_MIB = 1024


class Server:
    """A `tix lsp` process and the files it has published diagnostics for."""

    def __init__(self, tix: str, root: str):
        self.root = root
        self.proc = subprocess.Popen(
            [tix, "lsp"],
            stdin=subprocess.PIPE,
            stdout=subprocess.PIPE,
            stderr=subprocess.DEVNULL,
            cwd=root,
        )
        self.published: set[str] = set()
        self.responses: dict[int, dict] = {}
        self.next_id = FIRST_REQUEST_ID
        self.cond = threading.Condition()
        threading.Thread(target=self._read, daemon=True).start()

    def uri(self, path: str) -> str:
        return "file://" + os.path.join(self.root, path)

    def send(self, msg: dict) -> None:
        body = json.dumps({"jsonrpc": "2.0", **msg}).encode()
        self.proc.stdin.write(b"Content-Length: %d\r\n\r\n" % len(body) + body)
        self.proc.stdin.flush()

    def _read(self) -> None:
        while True:
            length = None
            while line := self.proc.stdout.readline().strip():
                if line.lower().startswith(b"content-length:"):
                    length = int(line.split(b":")[1])
            if length is None:
                return

            msg = json.loads(self.proc.stdout.read(length))

            # Responses to our requests.
            if "id" in msg and "method" not in msg:
                with self.cond:
                    self.responses[msg["id"]] = msg
                    self.cond.notify_all()
                continue

            # Server-to-client requests (configuration, registrations).
            if "method" in msg and "id" in msg:
                self.send({"id": msg["id"], "result": None})
                continue

            if msg.get("method") == "textDocument/publishDiagnostics":
                with self.cond:
                    self.published.add(msg["params"]["uri"])
                    self.cond.notify_all()

    def initialize(self) -> None:
        params = {"processId": os.getpid(), "rootUri": "file://" + self.root, "capabilities": {}}
        self.send({"id": 1, "method": "initialize", "params": params})
        time.sleep(1)
        self.send({"method": "initialized", "params": {}})

    def open(self, path: str) -> bool:
        """Open `path` and wait for its diagnostics. False on timeout."""
        with open(os.path.join(self.root, path)) as f:
            text = f.read()

        doc = {"uri": self.uri(path), "languageId": "nix", "version": 1, "text": text}
        self.send({"method": "textDocument/didOpen", "params": {"textDocument": doc}})
        with self.cond:
            return self.cond.wait_for(
                lambda: self.uri(path) in self.published, timeout=DIAGNOSTICS_TIMEOUT_SECS
            )

    def request(self, method: str, params: dict) -> dict | None:
        """Send a request and wait for its response. None on timeout."""
        self.next_id += 1
        request_id = self.next_id
        self.send({"id": request_id, "method": method, "params": params})
        with self.cond:
            self.cond.wait_for(
                lambda: request_id in self.responses, timeout=DIAGNOSTICS_TIMEOUT_SECS
            )
            return self.responses.pop(request_id, None)

    def inlay_hints(self, path: str) -> tuple[float, int]:
        """Seconds for inlay hints over the whole file, and the hint count."""
        with open(os.path.join(self.root, path)) as f:
            line_count = f.read().count("\n") + 1
        whole_file = {"start": {"line": 0, "character": 0}, "end": {"line": line_count, "character": 0}}
        params = {"textDocument": {"uri": self.uri(path)}, "range": whole_file}

        start = time.time()
        response = self.request("textDocument/inlayHint", params) or {}
        return time.time() - start, len(response.get("result") or [])

    def rss(self) -> tuple[int, int]:
        """Current and peak RSS in MiB."""
        with open(f"/proc/{self.proc.pid}/status") as f:
            status = dict(line.split(":", 1) for line in f if ":" in line)
        mib = lambda key: int(status[key].split()[0]) // KIB_PER_MIB
        return mib("VmRSS"), mib("VmHWM")

    def kill(self) -> None:
        self.proc.kill()


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("tix", help="tix binary")
    parser.add_argument("nixpkgs", help="nixpkgs checkout")
    parser.add_argument("files", nargs="*", default=DEFAULT_FILES, help="paths under nixpkgs")
    args = parser.parse_args()

    server = Server(os.path.abspath(args.tix), os.path.abspath(args.nixpkgs))
    server.initialize()
    start = time.time()

    for path in args.files:
        opened = time.time()
        ok = server.open(path)
        diagnostics = time.time() - opened
        inlay, _ = server.inlay_hints(path)
        rss, peak = server.rss()
        status = "ok" if ok else "TIMEOUT"
        print(
            f"  {path:55} {status:7} diag={diagnostics:5.2f}s inlay={inlay:5.2f}s rss={rss}MB peak={peak}MB",
            flush=True,
        )

    time.sleep(SETTLE_SECS)
    rss, peak = server.rss()
    print(f"  total {time.time() - start:.1f}s settled rss={rss}MB peak={peak}MB")
    server.kill()


if __name__ == "__main__":
    main()
