"""Compare `tix lsp` cost of generic mapped-type helpers against plain ones.

Generates two copies of a project, one per helper style, in which every file
imports `helpers.nix` and calls each helper many times:
- `mapped`: helpers annotated with Map, Partial, Pick, Keys and
  parameterized aliases.
- `plain`: the same helpers annotated with non-mapped types.
Opens every file in each, then prints mean diagnostics and inlay-hint
latency and the server's settled and peak RSS. Run through `dev lsp-stress`.

usage: lsp-stress.py TIX [--files N] [--calls M]
"""

import argparse
import importlib.util
import os
import sys
import tempfile
import time

HERE = os.path.dirname(os.path.abspath(__file__))
SETTLE_SECS = 3

HELPERS = {
    "mapped": """
/** type Flag(t) = { value: t, description?: string }; */
/** type Flags(r) = Map(r, k -> a -> Flag(a)); */
{
  /** type: flagsOf :: r -> Flags(r) */
  flagsOf = builtins.mapAttrs (k: v: { value = v; });
  /** type: withDefaults :: (r & { ... }) -> Partial(r) -> r */
  withDefaults = defaults: given: defaults // given;
  /** type: pickAB :: (r & { a: int, b: int, ... }) -> Pick(r, "a" | "b") */
  pickAB = r: { inherit (r) a b; };
  /** type: names :: r -> [Keys(r)] */
  names = builtins.attrNames;
}
""",
    "plain": """
{
  /** type: flagsOf :: { _: a, ... } -> { _: { value: a, description?: string } } */
  flagsOf = builtins.mapAttrs (k: v: { value = v; });
  /** type: withDefaults :: { ... } -> { ... } -> { ... } */
  withDefaults = defaults: given: defaults // given;
  /** type: pickAB :: { a: int, b: int, ... } -> { a: int, b: int } */
  pickAB = r: { inherit (r) a b; };
  /** type: names :: { ... } -> [string] */
  names = builtins.attrNames;
}
""",
}


def load_server_class():
    """`Server` from lsp-mem.py (a hyphenated name can't be imported)."""
    sys.dont_write_bytecode = True
    spec = importlib.util.spec_from_file_location("lsp_mem", os.path.join(HERE, "lsp-mem.py"))
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module.Server


def call_block(index: int, file_index: int) -> str:
    """One binding that calls every helper on its own record."""
    record = f'{{ a = {index}; b = {file_index}; c{index} = "x"; d = true; }}'
    return (
        f"  v{index} = let h = helpers; r = {record}; in {{\n"
        f"    flags = h.flagsOf r;\n"
        f"    merged = h.withDefaults r {{ a = 2; }};\n"
        f"    ab = h.pickAB r;\n"
        f"    keys = h.names r;\n"
        f"    use = (h.flagsOf r).a.value + (h.pickAB r).b;\n"
        f"  }};"
    )


def generate(root: str, style: str, files: int, calls: int) -> list[str]:
    """Write the project for `style`; returns its file paths, relative."""
    with open(os.path.join(root, "helpers.nix"), "w") as f:
        f.write(HELPERS[style])

    paths = []
    for file_index in range(files):
        body = "\n".join(call_block(i, file_index) for i in range(calls))
        path = f"f{file_index}.nix"
        with open(os.path.join(root, path), "w") as f:
            f.write(f"let helpers = import ./helpers.nix; in {{\n{body}\n}}\n")
        paths.append(path)
    return paths


def measure(server_class, tix: str, style: str, files: int, calls: int) -> str:
    with tempfile.TemporaryDirectory(prefix=f"lsp-stress-{style}-") as root:
        paths = generate(root, style, files, calls)
        server = server_class(tix, root)
        server.initialize()

        diagnostics, inlay, timeouts = 0.0, 0.0, 0
        for path in paths:
            opened = time.time()
            timeouts += not server.open(path)
            diagnostics += time.time() - opened
            inlay += server.inlay_hints(path)[0]

        time.sleep(SETTLE_SECS)
        rss, peak = server.rss()
        server.kill()

    count = len(paths)
    timed_out = f" TIMEOUTS={timeouts}" if timeouts else ""
    return (
        f"{style:7} diag={diagnostics / count * 1000:6.1f}ms inlay={inlay / count * 1000:6.1f}ms "
        f"(mean/file) settled rss={rss}MB peak={peak}MB{timed_out}"
    )


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("tix", help="tix binary")
    parser.add_argument("--files", type=int, default=20, help="files opened (default 20)")
    parser.add_argument("--calls", type=int, default=160, help="call blocks per file (default 160)")
    args = parser.parse_args()

    server_class = load_server_class()
    tix = os.path.abspath(args.tix)
    print(f"{args.files} files x {args.calls} call blocks")
    for style in ("plain", "mapped"):
        print(" ", measure(server_class, tix, style, args.files, args.calls), flush=True)


if __name__ == "__main__":
    main()
