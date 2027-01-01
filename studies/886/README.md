# Study 886 · Order changes and overlapping rectangles

[入口 · Overview](../../papers/886.md) · [中文](ZH.md) · [English](EN.md) · [中文 PDF](ZH.pdf) · [English PDF](EN.pdf) · [Archive](proof.zip) · [Digest](proof.zip.sha256)

## What is verified

[Lean source](P886.lean) · [Axiom reports](build.log) · [Integer audit](check.py) · [Audit log](check.log) · [Local graphs](examples.py) · [Graph log](examples.log)

The paper concerns a hypothetical degree-57 diameter-two Moore graph. For the numerical thresholds assume no Petersen copies and one three-cycle with 26 transpositions per pentagon. The parameter R counts claw positions of period at least seven. G counts closed rectangles of sizes 3×5, 4×5, 4×6, 5×5, 5×6 and 6×6 up to transposition. Y counts unordered pairs on one base whose row sets differ and whose column sets differ, with at least one common cell. Their common cells are counted only once per pair in Y.

**The main checked implication is S886.Weighted.consequence.** It combines the order inventory, the marked cell records and the grouping of contact weights by pair. Under the given hypotheses it proves R + 24G ≥ 2,711,072,000 and 45Y + 38R ≥ 47,927,880,000. If R = 0, it gives G ≥ 112,961,334, Y ≥ 1,065,064,000 and 2Y > 10G. The last inequality gives an eleven-partner witness by summing degrees. The graph-to-inventory construction and witness extraction are paper arguments. The analysis does not establish a positive global Petersen lower bound.

## Formalization map

The file imports Lean Std. Its 70 theorem declarations each have a corresponding axiom report. No project-specific axiom, placeholder proof, or native decision procedure is used.

| Paper | Checked in namespace S886 | Inputs or steps supplied on paper |
| --- | --- | --- |
| §§2–8 | Rect.weights, Rect.remove34, Global.valueSplit | State and grid bijections, constant orders giving rectangles, exclusions, and the one-arm inequality 36a ≤ M |
| §§9–11 | Circle.read, wordBound and totalCharge, Opposite.truncate and sumLimit | Form circular words from the graph, assign changed short ends to unpaired sides, and map mixed boundaries into two readings of reversed runs |
| §§12–15 | Opposite.stride, shift, disjoint and half, Global.mainBound, tall, zero, onlySix and starts | Window identities, cyclic summation, and the starting-position losses in the hypotheses of starts |
| §§16–18 | Axis.meet and rectangle, Intersection.sizes, diam, path5, crossed, chord and productBound | Identify equal supports with the charts, derive disjoint steps from matching uniqueness, embed paths and group common cells |
| §§19–22 | Sharing.localBound, sumBound, many and both, Intersection.distinctPairs and partnersSix, Weighted.localCost, lower, pairCost, upper, threshold and consequence | Cell incidence budgets, alignment of axis sets, grouping the weighted incidences by pair, and the interpretation of the degree average |

The fields of Global.Inventory include the host and three-position partitions, oneArm, lowEnds, the four side costs, turns and crossings for high runs, high-position conservation and the mark bound. Its readings need not be produced by a formal graph extractor. Circle.read separately constructs such a reading from a nonconstant or starred circular word. The cell records assume the incidence constraints explained in §§19–21, including j·m ≤ i+2j and j² ≤ 2v+2j for marked rectangles. The pair records use overlap caps of 20, 15 and 4. The same weight is counted at the cell and pair ends via the explicit grouped hypothesis. The auxiliary lemmas about individual paths and axes do not by themselves construct the global lists.

For the earlier correspondences see [Study 872](../872/ZH.md), [875](../875/ZH.md), [881](../881/ZH.md), [882](../882/ZH.md), [883](../883/ZH.md), [884](../884/ZH.md) and [885](../885/ZH.md). The new file compiles independently of those manuscripts.

## Independent finite checks

The integer audit checks all 1,143 retained word patterns of lengths three through six up to renaming short orders, the local multiplicity inequalities for 378 pairs of parameters and the numerical floors. The graph program uses common-neighbour tests on diagonal graphs. All 64 identical-support inputs and all 11,236 inputs with both supports changed and five common labels per axis have short cycles. It checks a one-cell positive control, bounds for marked axes and the 54 designated bases of the partial model in Study 884. Inputs are counted before quotienting by isomorphism. These small graphs do not constitute a test of every possible host graph.

## Reproduction

Use the Lean 4.19.0 release (Linux x86_64 commit 6caaee842e94), Python 3.12.16, a POSIX shell and sha256sum. Download the archive and its adjacent digest.

```sh
sha256sum -c proof.zip.sha256
python3 -m zipfile -e proof.zip replay886
cd replay886
sh replay.sh
PAGES=1 sh replay.sh
```

[replay.sh](replay.sh) checks [SHA256SUMS](SHA256SUMS), recompiles and rechecks the data in an empty temporary directory and compares three logs byte for byte. The axiom audit permits only propext, Classical.choice and Quot.sound. Normal replay requires no network or Mathlib. The optional last command also regenerates both PDFs via [render.py](render.py) and compares 48 RGB page digests at 144 dpi with [visual.log](visual.log). This uses PyMuPDF 1.26.6, fonttools 4.61.1, DejaVu Sans, Sans Bold and Sans Mono and PyMuPDF's bundled Chinese font. Set DEJAVU to the font directory if required. Other fonts or releases may change the pixel digests.
