# Study 909 · Pair obstructions for five-row completion

[研究入口](../../papers/909.md) · [中文正文](ZH.md) · [中文 PDF](ZH.pdf) · [English](EN.md) · [English PDF](EN.pdf) · [Reproduction archive](proof.zip) · [SHA-256 digest](proof.zip.sha256)

Zijia Zhang · 2027-01-03 · AI-assisted working paper, not peer reviewed. No priority claim.

## What the new bound covers

Keep all but five rows of the shift table in [Study 907](../../papers/907.md) §27 fixed. Redistribute arcs on the selected rows, preserving permutations. If the 1,485 remaining matchings can be completed without triangles or squares, **at least 129 of the 280 selected positions must change their three-bit shift**. A changed permutation image need not change its shift. The same lower bound therefore holds for changed images.

[Study 908](../../papers/908.md) §§12–14 gave 126 and showed that equality would require 38 disjoint paths. We rule out the whole equality configuration. In its distinguished cut the other four rows would contain eight marked cells each. Across these four sets, 384 pairs require a connection. At most 16 can be adjacent and at most 336 have a common cell neighbour. This argument uses diameter two. The deficit of 32 pairs is not an edge-deletion bound for partial graphs.

The binary result in §§3–9 applies to any completed table. For a balanced split into colours, designate 26 rows that always preserve colour and 24 that always reverse it. Each other row preserves colour in at most 22 positions. With a 25th reversing row, there are only five possible sorted profiles left by the tests. No assumption on permutation signs enters this result.

Equality at 129 is open. The matrix in §17 meets the seven aggregate cut bounds. We prove it fails the simultaneous neighbour test for a single row. Neither all-even tables in general nor the zero-Petersen case have been excluded.

## Proof and verification map

| Source and output | Claims and inputs |
| --- | --- |
| [Sums](Sums.lean) · [log](Sums.log) | List inequalities, double counting on two incidence lists and diagonal returns. |
| [Frame](Frame.lean) · [log](Frame.log) | Uses the local neighbour inventories from Star with the two selected sets, row and strip incidence counts. Derives the two parities, the unique hit in each quiet cell, saturation and per-cell demand. |
| [Pairs](Pairs.lean) · [log](Pairs.log) | Derives the cap of 22 from Frame, counting the ordered walks including their 54 returns per starting cell. The cross-row reach hypothesis is the diameter-two input. |
| [Unique](Unique.lean) · [log](Unique.log) | Uses the triangle and common-neighbour prohibitions to turn reach into exactly one connection on lists of distinct sites. |
| [Four](Four.lean) · [log](Four.log) | View adds four-row support and reach. Compare supplies the two directions of the row incidence data. Derives the common four-hit count identity and the two ordered tests. |
| [Patterns](Patterns.lean) · [log](Patterns.log) | Checks the finite classification and gives the F interval 80 to 98 under the comparison hypotheses. |
| [Coupled](Coupled.lean) · [log](Coupled.log) | Pairs masks and proves 129 for a five-row Projection with the applicable Bridge records. The exceptional fees are read from the same shift list. |
| [Equality](Equality.lean) · [log](Equality.log) | Conditional class bounds, local shape arithmetic, equality census and the numerical 129 matrix. |
| [Witness](Witness.lean) · [log](Witness.log) | Checks the four-neighbour inequality and derives the contradiction from the corresponding row totals. |

The previous modules [Model](Model.lean), [Star](Star.lean), [Repair](Repair.lean), [Costs](Costs.lean) and [Joint](Joint.lean) come from the archive of Study 908. Their reports are [Model](Model.log), [Star](Star.log), [Repair](Repair.log), [Costs](Costs.log) and [Joint](Joint.log). Together they supply 57 of the 119 theorem reports. The remaining 62 are new.

The paper constructs the geometric interpretation of Frame, View, Compare and Bridge. Matching row sums, the two colour inventories, the existence of a connecting cell, correspondence between the five shifts and seven cuts, and some equality-case interpretations are supplied by the written arguments. The Lean results are conditional on the records, with no end-to-end derivation from a definition of a Moore graph. The independent checker is a finite audit and does not decide graph existence.

## Reproduction

Use Linux, Lean 4.19.0 with its standard library, Python 3.11 or later, sha256sum and cmp. From a folder containing both archive files run

```sh
sha256sum -c proof.zip.sha256
python3 -m zipfile -e proof.zip replay909
cd replay909
sh replay.sh
```

[replay.sh](replay.sh) verifies [SHA256SUMS](SHA256SUMS), recompiles all 14 modules in a temporary directory, runs [check.py](check.py) and compares the individual outputs and [check.log](check.log). Expect “All 119 theorem reports and independent checks agree.” Only propext, Classical.choice and Quot.sound are allowed in the dependency reports. The checker enumerates the 249 sorted even quadruples, 792 shift multisets and all local tuples for the displayed certificate.

Run `PAGES=1 sh replay.sh` to include the 36 page checks. [render.py](render.py) uses PyMuPDF 1.26.6 with its bundled Han font, fonttools 4.61.1 and DejaVu Sans regular, bold and mono under /usr/share/fonts/truetype/dejavu. Set DEJAVU to change the font directory. The 144 dpi pixel digests in [visual.log](visual.log) require the same rasterizer and fonts.
