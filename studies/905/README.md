# Study 905 · Five matching tables at one pentagon

[研究入口](../../papers/905.md) · [中文](ZH.md) · [English](EN.md) · [中文 PDF](ZH.pdf) · [English PDF](EN.pdf) · [Reproduction archive](proof.zip) · [Digest](proof.zip.sha256)

## What changes

Assume a degree-57 Moore graph of diameter two. A pentagon is odd when its exterior return on 55 symbols is odd. A table is marked when its 55 rows contain an odd number of odd permutations. Summing the five marks modulo two recovers the pentagon bit. The proof uses projections of the same 2,970 far vertices. The sign convention differs by one bit from the full neighbourhood convention in [Study 359](../../papers/359.md). See [Study 406](../../papers/406.md) §4.

| Count | Bound |
|---|---|
| Single 56-cycle rows in the five tables of one odd pentagon, with 1, 3 or 5 marks | At most 271, 273 or 275 respectively |
| Odd pentagons reaching 274 or 275 single rows | At most 56,552,056. Each requires all 275 rows to be odd, and equal outside neighbourhoods at each of the five marked branch pairs |
| J, the sum of local counts over all Z odd pentagons with multiplicities | At most min(275Z, 15,689,400,726) |
| S, the number of distinct rooted triples with a single 56-cycle | **3S ≤ 715Z**, improving 815 in [Study 904](../904/EN.md). Also **S ≤ 95,072,254** out of 95,095,000 |

For the Petersen count P, track coverage H and long-turn count L of Study 904, the two consequences are **12H + 1,165L + 344,100P ≥ 1,040,034,996,000** and **4H + 7L + 300P ≥ 12,857,207,936**. The first agrees with the previous line when P = 0 and L = 871,416,000 and improves its slope above that value. Keep the separate bounds of [Study 903](../903/EN.md).

We have not excluded one odd pentagon with 275 single rows. Neither a positive lower bound for P nor the existence of the host is established. This AI-assisted working paper has not been peer reviewed.

## Verification scope

[P905.lean](P905.lean) imports Std and has 41 theorem reports in [build.log](build.log). [Bridge.lean](Bridge.lean) adds three in [bridge.log](bridge.log). It imports this study and a byte-identical copy of [P904.lean](P904.lean) from [the previous study](../904/P904.lean), which contributes 73 prior reports in [base.log](base.log). There are **44 new reports**, 117 including dependencies. The audit accepts only propext, Classical.choice and Quot.sound.

| Sections | Formal entry points | Inputs from the written argument |
|---|---|---|
| 2–9 | close, holes, splice, removePoint, stepSign, stepSum, joint | Identify each far vertex, its projections and the spliced row. Supply permutation sign multiplication, the block factorization in Step.factor and the sign of the product on occupied cells and holes in Ring.holeSign |
| 10–13 | ceiling, highLoad, twins, propagateSum, shadow, collision, ringSum | Identify the adjacent degrees, match the 56 contacts to a fixed table, supply row and turn parity and the incidence counts. The binary matrix corollary in §12 is written separately |
| 14–18 | cauchy, cellSum, sphere, allLayers, edges, packed, fiveTables, density | Identify ordered pairs with adjacent choices or second-sphere edges. Supply Layer.regular and Layer.common by counting walks, and identify the shared totals in Census |
| 19–20 | fourth, faceFloor, faces, squareCap, loadCap, tableSum, uncovered, absolute | Supply the fourth-branch lists, their counts and the equality of the two readings of the second moment |
| 21–22 | bounds, test, link, combined, trigger | Supply the two census records and Alignment. The earlier graph inputs are listed in [Study 904](../904/README.md). The trigger requires a strict upper bound that has not been shown |

The results are formal implications on these data. The construction of the records from the bare graph axioms remains outside Lean.

## Independent checks

[check.py](check.py) constructs the Petersen and Hoffman–Singleton graphs and checks all 1,272 pentagons, including every splice and the order-dependent sign correction. It tests ordered-pair counts for 26 vertex-pair selections on each graph. One affine array has order 55 and consistent holes. Another 32 trials vary the reference maps only to exercise the parity calculation. They are not host graph constructions. Other checks include 32,768 small root markings, 1,024 near-full profiles and 45,472 possible numerical table triples. See [check.log](check.log).

## Reproduction

Use Lean 4.19.0, Python 3.12, a POSIX shell and sha256sum. Put the archive and its digest together and run

```sh
sha256sum -c proof.zip.sha256
python3 -m zipfile -e proof.zip replay905
cd replay905
sh replay.sh
```

[replay.sh](replay.sh) verifies [SHA256SUMS](SHA256SUMS), compiles all three Lean files in a fresh directory, reruns the independent checks and compares all four logs byte for byte. This part needs neither Mathlib nor network access.

For page checks use `PAGES=1 sh replay.sh`. The [renderer](render.py) uses PyMuPDF 1.26.6, fonttools 4.61.1, DejaVu Sans, Sans Bold, Sans Mono and the bundled Chinese font. Set DEJAVU to the font directory if needed. [visual.log](visual.log) records 48 RGB digests at 144 dpi. Font versions can affect these digests.
