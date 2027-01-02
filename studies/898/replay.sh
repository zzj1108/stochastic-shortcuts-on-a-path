#!/bin/sh
set -eu
cd "$(dirname "$0")"
case "$(lean --version)" in
  *"version 4.19.0,"*) ;;
  *) echo "Use the Lean 4.19.0 release." >&2; exit 1;;
esac
sha256sum -c SHA256SUMS
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cp Base898.lean P898.lean check.py "$tmp/"
(
    cd "$tmp"
    export LEAN_PATH=.
    lean -j3 -o Base898.olean Base898.lean >build.log || { cat build.log; exit 1; }
    lean -j3 P898.lean >>build.log || { cat build.log; exit 1; }
    python3 -B check.py >check.log
)
for f in check.log build.log; do cmp "$f" "$tmp/$f"; done
echo 'All 108 theorem reports and independent checks agree.'
if [ "${PAGES:-0}" = 1 ]; then
    cp ZH.md EN.md render.py "$tmp/"
    (cd "$tmp" && python3 -B render.py >visual.log)
    cmp visual.log "$tmp/visual.log"
    echo 'All 48 page pixel digests agree.'
fi
