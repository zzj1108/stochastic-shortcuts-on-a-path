# Study 884 · Counting fully reversed six-cycles

[入口 · Overview](../../papers/884.md) · [中文](ZH.md) · [English](EN.md) · [中文 PDF](ZH.pdf) · [English PDF](EN.pdf) · [Archive](proof.zip) · [Digest](proof.zip.sha256)

**核验范围**　本文给出全周期反向记录及双六周期部分的数值上界。Lean 4.19.0 核验了从匹配及计数记录到结论的 57 个定理，包含在 56 个子点上从单周搬运推出两周旋转的证明。由原图构造这些记录仍有纸面论证。局部构造由 Python 单独检查。全局正下界仍未证明。

## Statements

This AI-assisted working paper has not undergone peer review. Assume a Moore graph of degree 57 and diameter two. Let P count Petersen copies by vertex set. Retain the directed runs Xᵣ of [Study 883](../883/EN.md), and write Qᵣ for the contribution with period six on both sides. Y counts open states containing both short and long pentagon positions. z counts unordered fully reversed pairs of period-six sides.

    X₈ + Y ≤ X₄ + Y ≤ min(15,685,488,000, 15,104,544,000 + 120P)
    Q₈ = 12z ≤ Q₄ ≤ 15,374,268,000
    P = 0   ⇒   Q₄ ≤ 13,693,563,000   and   z ≤ 1,141,130,250

In particular, if J counts positions with period five or at least seven, then X₄ ≤ Q₄ + 2J and X₈ ≤ Q₈ + J. The stronger six-on-six ceiling cannot simply be applied to all runs. The lower inequality 338,884,000 ≤ z used in Section 21 requires P = 0, the minimum long pentagon count and J = 0.

## Proof boundary

[P884.lean](P884.lean) imports Std. Its 57 theorems have individual reports in [build.log](build.log). The statements are implications on explicit records. The file contains no end-to-end derivation of those records from a strongly regular graph. All names below have prefix S884.

| Sections | Lean entry points | Geometry or enumeration supplied to the proofs |
| --- | --- | --- |
| 2–7 | Windows.localCost, crossing, cap, sharpConditions | The window correspondence of Studies [872](../872/EN.md) and [883](../883/EN.md) and the pentagon incidence totals. Census identifies the total endpoint weight and the number of changes in the two readings. Slot.eight is bounded by its four-step indicator. |
| 8–10 | Phase.lap, cancel, balance, closed, triple and Boundary | Consistent origins and the decomposition of the directed face sides into opposite pairs and free sides in Phase.Book. The paper proves that a residual support is empty or has at least three edges. |
| 11–14 | Six.nineForces, union, last, basic, pairCap and General.universal | The transposition construction in [868](../868/EN.md), the matching arc partition, reversal involution and the grouping by branch pair. Six.Frontier assumes the support bound. Six.Root supplies the capacity, side split and lower bound two per occupied pair at capacity. |
| 15–18 | Overlap.square, rotation, commutes, four, noFour and Six.fourCap, global | The paper constructs the two orders and one-lap transport on the doubled triangle. Overlap.Chart uses Fin 56 and the one-lap alternatives. Lean derives the rotation. Six.Measured requires witnesses for a proposed partial match there, the single-side exclusion, evenness and one-start budget. |
| 19–21 | General.other, pressure, survivingInterval and Signs.types, tetra, spread, dichotomy | The period split, earlier lower inequality and sign interpretation come from the paper. Signs.Pure supplies the disjoint groups of triples for the 54 other branches. The numerical deductions are formal. |

The global sign refinement with t centres in Section 21 sums the individual bounds. The flip propagation in Section 7 and extraction of a residual triangle from graph incidence remain in the text. The equality patterns are necessary candidates only.

## Independent computation

[check.py](check.py) audits the theorem reports, checks 64 short-edge masks, 202 nonconstant partitions, 96 commuting permutation and shift pairs on six labels, small residual supports, pure-period sign constraints and the integer bounds. See [check.log](check.log). The finite permutation enumeration alone does not cover unequal supports. The formal propagation argument does.

[examples.py](examples.py) builds the graphs in Sections 22–23 and reconstructs the matching maps on the large partial chart. It checks common neighbours for every vertex pair and searches for the six-child cycle around every possible Petersen claw. A positive control returns one copy. See [examples.log](examples.log). Only 162 of 1,596 branch pairs have direct matchings at the designated root. There is no claim of extension to a Moore graph.

## Reproduction

Use the Lean 4.19.0 release (Linux x86_64 commit 6caaee842e94), Python 3.12.16, a POSIX shell and sha256sum. Download the archive and its adjacent digest.

```sh
sha256sum -c proof.zip.sha256
python3 -m zipfile -e proof.zip replay884
cd replay884
sh replay.sh
PAGES=1 sh replay.sh
```

[replay.sh](replay.sh) checks [SHA256SUMS](SHA256SUMS), recompiles and rechecks the data in an empty temporary directory and compares three logs byte for byte. The axiom audit permits only propext, Classical.choice and Quot.sound. Normal replay requires no network or Mathlib. The optional last command also regenerates both PDFs via [render.py](render.py) and compares 48 RGB page digests at 144 dpi with [visual.log](visual.log). This uses PyMuPDF 1.26.6, fonttools 4.61.1, DejaVu Sans, Sans Bold and Sans Mono and PyMuPDF's bundled Chinese font. Set DEJAVU to the font directory if required. Other fonts or releases may change the pixel digests.
