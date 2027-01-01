# Study 887 · Neighbourhoods of closed rectangles and matching completion

[入口 · Overview](../../papers/887.md) · [中文](ZH.md) · [English](EN.md) · [中文 PDF](ZH.pdf) · [English PDF](EN.pdf) · [Archive](proof.zip) · [Digest](proof.zip.sha256)

## Result and hypotheses

[New Lean source](P887.lean) · [Axiom reports](build.log) · [Imported source](P886.lean) · [Base reports](base.log) · [Numerical check](check.py) · [Numerical log](check.log) · [Grid verifier](grid.py) · [Seeds](seed.txt) · [Grid log](grid.log)

Throughout, assume a hypothetical 57-regular diameter-two Moore graph without a Petersen copy. Use the six closed rectangle types of [Study 886](../886/README.md). Count unordered pairs on a common base sharing a cell and changing both support sets. Every rectangle has at most 882 such partners, at most 18 meeting it in ten or more cells and at most eight in thirteen or more. These upper bounds do not require the minimum pentagon hypothesis.

Write R for claw positions of period at least seven and L for long pentagon occurrences. At L = 871,416,000 we obtain 12Y + 19R ≥ 24,907,974,000 for the number Y of partner pairs. Some rectangle needs at least 41 partners if R ≤ 10,132,744. At R = 0 under the same minimum hypothesis, at least 22,360 rectangles need this many partners and Y ≥ 2,075,664,500. Section 21 also gives a sufficient condition with no exact minimum hypothesis. No optimality of the constants or positive global Petersen lower bound is asserted.

## What the formalization covers

The [previous file](P886.lean) is byte-identical to Study 886 at commit e15cfa24f708c3682530eecab00dfbe628c0410e. It builds first. The new file imports its definitions and proof of Global.mainBound. The audit checks every theorem report, 70 imported and 41 new. The two sets of integer coefficients were selected experimentally and are proved by finite checks in Lean, independently repeated in Python.

| Paper | Lean declarations in S887 | Scope |
| --- | --- | --- |
| §§2–8 | Grid.noInner, pack, cap, singles, dedup, fan and Shared.ceiling | The local relation has diagonal steps, neighbour uniqueness in columns, no triangle and unique two-step middles. Three chosen row matches cannot stay internal. Counting fresh columns gives the singleton cap, then the family ceiling. |
| §§9–11 | Shared.internal, slots, mate, cut, sumCut and limits | Counts for internal steps and distinct labels, two separate capacities, and the cutoffs at ten and thirteen cells. |
| §§13–18 | Price.tables, lines, Ledger.pairBound, cellBound, atPlace, slotLimit and doubleCount | All shape and intersection parameters, both integer tables, local capacities, list sums and their two inequalities. |
| §§19–22 | Main.primary, allLengths, trade, threshold, partners, robust, exceptions and many | Combines the earlier inventory with the new counts, obtains a witness by induction on the rectangle list and bounds the number of witnesses. Signed K is represented by the difference between expense and saving. |

**Paper interfaces.** The file does not construct the entire inventory from an adjacency matrix. It retains the explicit [earlier hypotheses](../886/README.md), including counting windows and charging changes of order. The paper identifies the grid coordinates, shows the transposition bound m ≤ 26 and assigns one record per meeting. The key additional inputs are as follows.

- Shared.Fan records the area, summed incidences at most 25 per cell, the two internal slot budgets of at most 108, and, for area 36, the equality identifying singleton counts with Grid.Local site records. The bound 882 is derived in Shared.ceiling.
- Ledger.Pair uses the common-label range and internal step exclusion. Ledger.Place uses distinct labels with the current and two adjacent labels removed. Ledger.Match groups claims by cells and pairs and compares minimum fees with the occupied slots. The actual graph incidences furnish these identifications in §§9 and 13–18.
- Main.Data links cell totals to the old area weights, and identifies the sum of pair credits with four times the area-weighted degree sum. Its lists need not be created by a formal graph extractor. The exception count uses at most 260 extra long positions per exceptional pentagon.

## Independent checks

[check.py](check.py) verifies the six possible internal assignments, all subsets of the short cycles, both price tables on 1,259 admissible size records each and the constants. [grid.py](grid.py) expands a fixed witness found by randomized search. No search or randomness is required for replay.

Each line in [seed.txt](seed.txt) stores a central row and column, five offsets and a four-bit orientation value. The two outside label groups are 6–30 and 31–55. The program applies 25 simultaneous translations, and inserts all diagonal edges for each product. It also inserts the base, the branch stars and every cell-to-axis edge. All 850 listed partners intersect the central six by six in one cell each. The resulting partial graph on 3,250 vertices has 19,171 edges. All 399,410 two-edge paths have nonadjacent ends and unique middles.

For the Petersen check, deleting the grid cells leaves a tree. Any copy therefore has a centre in the grid. At every such vertex the program takes every three neighbours as branches and follows the unique matches through their children, checking for a two-cycle. A missing match ends that walk. A Petersen copy would have two children on each branch forming a six-cycle and would be detected. This check is computational and separate from Lean. The 850-partner example violates the completion bound on 34 cells. Deleting one translate from each seed gives an 816-partner subgraph. No completion of that subgraph is claimed.

## Reproduction

Use the Lean 4.19.0 release (Linux x86_64 commit 6caaee842e94), Python 3.12.16, a POSIX shell and sha256sum. Download the archive and its adjacent digest.

```sh
sha256sum -c proof.zip.sha256
python3 -m zipfile -e proof.zip replay887
cd replay887
sh replay.sh
PAGES=1 sh replay.sh
```

[replay.sh](replay.sh) checks [SHA256SUMS](SHA256SUMS), recompiles and rechecks the data in an empty temporary directory and compares four logs byte for byte. The axiom audit permits only propext, Classical.choice and Quot.sound. Normal replay requires no network or Mathlib. The optional last command also regenerates both PDFs via [render.py](render.py) and compares 48 RGB page digests at 144 dpi with [visual.log](visual.log). This uses PyMuPDF 1.26.6, fonttools 4.61.1, DejaVu Sans, Sans Bold and Sans Mono and PyMuPDF's bundled Chinese font. Set DEJAVU to the font directory if required. Other fonts or releases may change the pixel digests.
