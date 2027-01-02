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
cp P903.lean Cert.lean Rank.lean Model.lean P907.lean Bounds.lean Joint.lean P904.lean P905.lean Bridge.lean P906.lean check.py "$tmp/"
(
    cd "$tmp"
    export LEAN_PATH=.
    lean -j3 -o P903.olean P903.lean >tracks.log || { cat tracks.log; exit 1; }
    lean -j3 -o P904.olean P904.lean >base.log || { cat base.log; exit 1; }
    lean -j3 -o P905.olean P905.lean >build.log || { cat build.log; exit 1; }
    lean -j3 -o Bridge.olean Bridge.lean >bridge.log || { cat bridge.log; exit 1; }
    lean -j3 -o P906.olean P906.lean >new.log || { cat new.log; exit 1; }
    lean -j3 -o Cert.olean Cert.lean >cert.log || { cat cert.log; exit 1; }
    lean -j3 -o Rank.olean Rank.lean >rank.log || { cat rank.log; exit 1; }
    lean -j3 Model.lean >model.log || { cat model.log; exit 1; }
    lean -j3 -o P907.olean P907.lean >study.log || { cat study.log; exit 1; }
    lean -j3 -o Bounds.olean Bounds.lean >bounds.log || { cat bounds.log; exit 1; }
    lean -j3 Joint.lean >joint.log || { cat joint.log; exit 1; }
    python3 -B check.py >check.log
)
for f in base.log build.log bridge.log new.log tracks.log cert.log rank.log model.log study.log bounds.log joint.log check.log; do cmp "$f" "$tmp/$f"; done
echo 'All 280 theorem reports and independent checks agree.'
if [ "${PAGES:-0}" = 1 ]; then
    cp ZH.md EN.md render.py "$tmp/"
    (cd "$tmp" && python3 -B render.py >visual.log)
    cmp visual.log "$tmp/visual.log"
    echo 'All 64 page pixel digests agree.'
fi
