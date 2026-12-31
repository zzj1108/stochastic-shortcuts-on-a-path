#!/bin/sh
set -eu
cd "$(dirname "$0")"
case "$(lean --version)" in
  *"version 4.19.0,"*) ;;
  *) echo 'Use Lean 4.19.0 from the release distribution.' >&2; exit 1;;
esac
sha256sum -c SHA256SUMS
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cp P868.lean check.py matchings.txt "$tmp/"
(cd "$tmp" && lean -j4 P868.lean >build.log && python3 check.py >check.log)
cmp build.log "$tmp/build.log"
cmp check.log "$tmp/check.log"
echo 'Lean declarations, axiom reports and independent checks agree.'
if [ "${PAGES:-0}" = 1 ]; then
  cp ZH.md EN.md render.py "$tmp/"
  (cd "$tmp" && python3 render.py >visual.log)
  cmp visual.log "$tmp/visual.log"
  echo 'All 50 page pixel digests agree.'
fi
