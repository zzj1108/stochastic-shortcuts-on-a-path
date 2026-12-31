#!/bin/sh
set -eu
cd "$(dirname "$0")"
case "$(lean --version)" in
  *"version 4.19.0,"*) ;;
  *) echo 'Use the Lean 4.19.0 release.' >&2; exit 1;;
esac
sha256sum -c SHA256SUMS
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cp P870.lean check.py encode.py graphs.py joins.txt trials.txt old.txt "$tmp/"
(
    cd "$tmp"
    python3 -B graphs.py >graphs.log &
    worker=$!
    result=0
    lean -j4 P870.lean >build.log || result=1
    wait "$worker" || result=1
    if [ "$result" -ne 0 ]; then cat build.log; exit 1; fi
    python3 -B check.py >check.log
)
for f in check.log graphs.log build.log; do cmp "$f" "$tmp/$f"; done
echo 'All axiom reports, finite checks and graph counts agree.'
if [ "${PAGES:-0}" = 1 ]; then
    cp ZH.md EN.md render.py "$tmp/"
    (cd "$tmp" && python3 -B render.py >visual.log)
    cmp visual.log "$tmp/visual.log"
    echo 'All 40 page pixel digests agree.'
fi
