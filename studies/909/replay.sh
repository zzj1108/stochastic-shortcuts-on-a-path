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
units="Model Star Repair Costs Joint Sums Frame Pairs Coupled Unique Four Patterns Equality Witness"
cp *.lean check.py "$tmp/"
(
    cd "$tmp"
    export LEAN_PATH=.
    for f in $units; do
        lean -j3 -o "$f.olean" "$f.lean" >"$f.log" || { cat "$f.log"; exit 1; }
    done
    python3 -B check.py >check.log
)
for f in $units check; do cmp "$f.log" "$tmp/$f.log"; done
echo 'All 119 theorem reports and independent checks agree.'
if [ "${PAGES:-0}" = 1 ]; then
    cp ZH.md EN.md render.py "$tmp/"
    (cd "$tmp" && python3 -B render.py >visual.log)
    cmp visual.log "$tmp/visual.log"
    echo 'All 36 page pixel digests agree.'
fi
