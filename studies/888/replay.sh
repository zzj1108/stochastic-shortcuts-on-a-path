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
cp P888.lean check.py orders.py repair.py charges.json seed.txt "$tmp/"
(
    cd "$tmp"
    python3 -B orders.py >orders.log &
    worker=$!
    result=0
    export LEAN_PATH=.
    python3 -B repair.py >repair.log || result=1
    lean -j4 P888.lean >build.log || result=1
    wait "$worker" || result=1
    if [ "$result" -ne 0 ]; then cat build.log; exit 1; fi
    python3 -B check.py >check.log
)
for f in check.log orders.log repair.log build.log; do cmp "$f" "$tmp/$f"; done
echo 'All axiom reports, finite checks and completion certificates agree.'
if [ "${PAGES:-0}" = 1 ]; then
    cp ZH.md EN.md render.py "$tmp/"
    (cd "$tmp" && python3 -B render.py >visual.log)
    cmp visual.log "$tmp/visual.log"
    echo 'All 48 page pixel digests agree.'
fi
