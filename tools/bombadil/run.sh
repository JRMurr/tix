#!/usr/bin/env bash
# Run the Bombadil Helix spec against a tix binary.
#
# usage: run.sh <tix-binary> [fixture-dir] [bombadil args...]
#
# The fixture is copied to a temp dir so stray saves can't touch the repo.
# Its first two .nix files (sorted) are opened side by side in Helix; every
# file must type-check cleanly on disk (the spec's oracle relies on it).
# Requires `bombadil` and `hx` on PATH.
#
# Each action waits for TIX_BOMBADIL_QUIESCENCE_MS (default 1000) of terminal
# silence, so a few no-op actions span the spec's settle time; the terminal
# driver has no explicit wait action.
set -euo pipefail

here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
tix="$(realpath "${1:?usage: run.sh <tix-binary> [fixture-dir] [bombadil args...]}")"
fixture="$(realpath "${2:-$here/fixtures/basic}")"
shift $(($# < 2 ? $# : 2))

work="$(mktemp -d -t tix-bombadil.XXXXXX)"
trap 'rm -rf "$work"' EXIT

cp -r "$fixture" "$work/ws"
mkdir -p "$work/config/helix" "$work/bin"
cp "$here/helix/config.toml" "$here/helix/languages.toml" "$work/config/helix/"
ln -s "$tix" "$work/bin/tix"

mapfile -t files < <(cd "$work/ws" && find . -name '*.nix' | sort | head -n 2)
if [ "${#files[@]}" -lt 2 ]; then
  echo "fixture needs at least two .nix files: $fixture" >&2
  exit 1
fi

trace="$(realpath -m "${TIX_BOMBADIL_TRACE:-$PWD/bombadil-trace.json}")"
echo "workspace: $work/ws (files: ${files[*]})" >&2
echo "trace: $trace" >&2

cd "$work/ws"
PATH="$work/bin:$PATH" XDG_CONFIG_HOME="$work/config" \
  bombadil terminal test \
  --specification "$here/spec.ts" \
  --quiescence-timeout-ms "${TIX_BOMBADIL_QUIESCENCE_MS:-1000}" \
  --output-path "$trace" --output-path-overwrite \
  "$@" \
  -- hx --vsplit "${files[@]}"
