set -eu
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cp test.py "$tmp/"
for s in triples direct independent4; do g++ -O3 -std=c++17 "$s.cpp" -o "$tmp/$s"; done
(cd "$tmp"; ./triples > primary; ./direct > secondary; ./independent4 > fourth; python3 test.py)
cmp catalog.txt "$tmp/catalog.txt"
python3 -c "import sys; assert open(sys.argv[1]).read() in open('Main.lean').read()" "$tmp/rows.inc"
cat "$tmp"/{primary,secondary,fourth}
test "$(cat "$tmp/secondary")" = "$(printf '0\n32\n0\n0')"
test "$(cat "$tmp/primary")" = "$(printf '21058 0\n19680 32\n20808 0\n18432 0')"
