# Study 897 · Two rectangle-disjoint matchings of size 19

[入口 · Overview](../../papers/897.md) · [中文](ZH.md) · [English](EN.md) · [中文 PDF](ZH.pdf) · [English PDF](EN.pdf) · [Replay archive](proof.zip) · [Digest](proof.zip.sha256)

## The result

Assume a degree-57 Moore graph of diameter two with no Petersen copy. Use the six rectangle types of [Study 887](../887/EN.md) at a fixed base edge, with weights 45, 40, 48, 50, 60 and 72 in type order. Their sum is Dₑ. Rectangles meeting at a cell are partners if both axis supports differ. Take the 19-core of this partner graph. A record at a middle z consists of a grid neighbour p, the unique sending rectangle owning zp and a partner receiving rectangle containing p but avoiding z. Both rectangles must be in the core. A batch matches nineteen distinct endpoints to nineteen distinct receivers at one middle.

**At Dₑ ≥ 87,538 every first batch has an extension to a second batch at another middle.** No rectangle in either role of the first batch appears in either role of the second. The two batches together use between 58 and 76 rectangles. Distinct rectangles may meet in grid cells.

The right column assumes in addition that D, the sum of Dₑ, is at least 28C with C = 290,472,000 based cells. The rows overlap.

| Dₑ at least | Guaranteed selection at this base | Bases under D ≥ 28C |
| ---: | --- | ---: |
| 84,802 | One batch in the 19-core | ≥ 1,743 |
| 87,538 | Two batches and four further stars on 191 different rectangles | ≥ 160 |
| 87,754 | The preceding selection after any three deletions, or one batch after any 41 deletions | ≥ 33 |
| 87,765 | Two batches and four further stars on 195 different rectangles | ≥ 26 |
| 87,808 | For any first batch, at least 29 record-disjoint extensions and at least six possible new middles | ≥ 1 |

At 87,808 one can choose 317 batches with no repeated record. A record is indexed by base, middle, endpoint and receiver. The 29 possible second batches can share rectangles with one another. Each avoids the entire first batch. The written double count in §22 gives at least 4,597 unordered pairs distinguished by record sets. This does not count distinct unions of rectangles.

## Why the second batch can move

[Study 896](../896/EN.md) gave a first batch at 87,125. We count again using only type 35 inside the same core. Each such receiver uses the two remaining short-axis labels itself, so any other sender exits its short support. We also recover capacity in cells free of fringe rectangles. The new certificate bounds the sum of the local excesses above eighteen, taking the heavier of the two weight systems at each middle. This prevents double counting.

At 87,538 we can now exclude 38 arbitrary rectangles, then recompute the core. Reserve the nineteen receivers and all senders used in the first batch. If needed, exclude more rectangles through the first middle until at most nine remain there. At most 26 passed through that middle initially. At most nineteen are senders, so these extra exclusions still fit the budget. Nine remaining senders supply at most eighteen endpoints. The second matching must occur elsewhere. The additional stars are then chosen from the original core.

[Study 886](../886/EN.md) §13 and Study 887 §§19–20 supply the earlier global inequality. It implies the area hypothesis when R₇ = Δ = 0. Without that hypothesis, failure of even one batch everywhere forces 16R₇ + 54Δ ≥ 1,671,140,250 + E. The possibility of four coexisting stars and the global positive Petersen lower bound remain unresolved.

## Verification map

[Lean source](P897.lean) · [Axiom reports](build.log) · [Independent checker](check.py) · [Check log](check.log)

The Lean development imports Std and prints 90 theorem reports. It starts from explicit local and counting hypotheses. Constructing these data from the Moore graph axioms remains a written part of the argument.

1. Geometry.mixed handles short paths given girth and edge ownership. Geometry.threeFree and Geometry.matrix address internal losses and distance profiles. The manuscript derives the grid, transpositions, ownership and physical slots.
2. Sum.Pair and Sum.Data supply incidence lists, payment and capacity identities. Sum.rawPair checks prices, Sum.counted proves the demand identity, Sum.cell applies the two worst choices and six kernel-checked slices. Sum.master sums with the peeling bound. Sections 12–17 explain how to obtain the identities, including the endpoint allocation at fringe-free cells.
3. Flow.Ends and Flow.accounted express local assignments and the grouped mass estimate. Flow.guardWeights, guardLower, marks, adjusted and lower verify the type-35 bound, quotas and combined local estimate. Flow.Site and Ledger supply support, per-edge bounds, receiver data, the choice of the larger mass and the transfer of totals from endpoints to middles.
4. Flow.receiver and Ledger.gate enforce receiver capacity. Bip.dual proves matching-cover duality. Flow.deletion, restricted, unblocked and packing permit repeated extraction with no duplicate record at a middle. Flow.direct, exactSurplus, dense and manyOrTwenty give bounds for the supplied lists. Flow.spread and alternatives use the global inputs of §23.
5. Selection.Family supplies the residual data for each exclusion list, the area loss and the interpretation of matches as batches in the original core. Selection.pad, move, extend, twice, robust and freshPair prove the exclusion and separation statements. Stars.joint and high apply the Pick hypothesis of [Study 892](../892/EN.md) §§19–20 to a reservation of 58 to 76 rectangles. The interpretation of different sites as distinct middles, core nesting, joining the interfaces and the final count of unordered pairs are explained in the manuscript.
6. The independent Python program checks 115,992 meeting profiles, 109,620 cell tests, 324 quotas, 749 rebate cases, 125 sender cases and 38 star reservations. It also tests matching duality on all 4,096 three-by-four graphs. Price discovery used optimization. Verification needs only exact arithmetic.

## Reproduction

Use the Lean 4.19.0 release (Linux x86_64 commit 6caaee842e94), Python 3.12.16, a POSIX shell and sha256sum. Download the archive and its adjacent digest.

```sh
sha256sum -c proof.zip.sha256
python3 -m zipfile -e proof.zip replay897
cd replay897
sh replay.sh
PAGES=1 sh replay.sh
```

[replay.sh](replay.sh) checks [SHA256SUMS](SHA256SUMS), recompiles and rechecks the data in an empty temporary directory and compares two logs byte for byte. The axiom audit permits only propext, Classical.choice and Quot.sound. Normal replay requires no network or Mathlib. The optional last command also regenerates both PDFs via [render.py](render.py) and compares 48 RGB page digests at 144 dpi with [visual.log](visual.log). This uses PyMuPDF 1.26.6, fonttools 4.61.1, DejaVu Sans, Sans Bold and Sans Mono and PyMuPDF's bundled Chinese font. Set DEJAVU to the font directory if required. Other fonts or releases may change the pixel digests.
