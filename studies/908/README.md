# Study 908 · Completion obstructions for all-even tables

[研究入口](../../papers/908.md) · [中文](ZH.md) · [中文 PDF](ZH.pdf) · [English](EN.md) · [English PDF](EN.pdf) · [Reproduction archive](proof.zip) · [Digest](proof.zip.sha256)

Zijia Zhang · 2027-01-02 · AI-assisted working paper, not peer reviewed. No priority claim.

## Findings

Fix the table of [Study 907](../../papers/907.md) §27. At most **81,788 of 83,160** missing edges can be inserted while preserving the branch matchings and avoiding triangles and squares. At most **1,460 of the 1,485** blocks can be full. These bounds concern this fixed table. Qualitative exclusion already follows from the translation obstruction in [493](../../papers/493.md) and [494](../../papers/494.md).

Even with arbitrary redistribution of arcs on any four rows the table cannot be completed. For any successful five-row change, at least **126 of the 280 cells** must change their three-bit shift. The seven separate tests alone give 122. A row appearing in four of them couples the costs. The bound 126 is tight for the marginal test in §13. Equality in a full graph would also force 18 clients with a single shift error among their neighbours and 38 vertex-disjoint paths joining pairs of errors. Whether equality can occur in a matched graph is open.

A second table retains all-even rows without transpositions. It has no nonconstant abelian relation of the indicated form. Its optimized binary and eight-class errors are 60 and 138, meeting both aggregate tests of [496](../../papers/496.md). Yet four rows alone force 92 nonfull cells. This separates aggregate distance from branch capacity.

For a complete graph, write E for the number of even rooted triples and D for their total number of labels outside one longest cycle per triple. Unswitched same-colour repeats recover the number of tables with an odd number of odd rows. Together with a second moment this gives the correction in §24. If the Petersen count P vanishes, the upper bound reduces to D ≤ 52E−Y. Because Y ≤ 49E, this upper bound cannot contradict D ≥ 3E. No positive global lower bound on P or resolution of degree-57 existence is claimed.

## Verification map

| Modules and logs | Scope |
| --- | --- |
| [Star](Star.lean) · [log](Star.log) | Named graph sites, edges between anchors, triangle and common-neighbour rules. A full cell with the stipulated neighbour list has equal tail and head inventories. The original table excludes full cells on nonzero-shift rows. |
| [Repair](Repair.lean) · [log](Repair.log) | Parity forces a crossing donor, sharing is impossible within a row, and the loss follows for the supplied stock. All 4,096 ordered four-shift inputs are checked. |
| [Costs](Costs.lean) · [log](Costs.log) | Column and Projection record cut counts, fee lists and incidence sums. The file derives the separate bounds. |
| [Joint](Joint.lean) · [log](Joint.log) | Link specifies the same row's four charges. The file proves 126 and equality constraints, verifies the marginal example and proves the 18 and 38 counts for the stated witness inventory. |
| [Trade](Trade.lean) · [log](Trade.log) | Concrete column replacement, cycle certificates and digit frequencies. |
| [Cuts](Cuts.lean) · [log](Cuts.log) | Exhaustion of balanced block masks, the seven numerical minima and the final rounding conditional on cut costs. |
| [Repeat](Repeat.lean) · [log](Repeat.log) | Cycle bounds and the recovery and upper inequalities from Census and Reading. |
| [Model](Model.lean) · [log](Model.log) and [P904](P904.lean) · [log](P904.log) | Earlier modules distributed for an independent build. |

The 63 new theorem reports and 84 inherited reports concern the stated records. Constructing the records from an arbitrary graph, computing stocks and incidence data, and identifying the same row across cuts are written arguments. The proof of abelian rigidity, the optimization over arbitrary label partitions and the matrix and incidence double counts are also on paper. The unswitched calculation uses [905](../../papers/905.md) §§4–12. See [904](../../papers/904.md) §2 for the ten roots per Petersen copy and [907](../../papers/907.md) §29 for D + 10P ≥ 3E. There is no end-to-end formal verification from a Moore graph definition.

## Reproduction

Use Lean 4.19.0 with Std, Python 3.11 or newer, sha256sum and cmp on Linux. Run from the folder containing both archive files.

```sh
sha256sum -c proof.zip.sha256
python3 -m zipfile -e proof.zip replay908
cd replay908
sh replay.sh
```

[replay.sh](replay.sh) checks [SHA256SUMS](SHA256SUMS), builds all nine modules in a temporary directory and compares each log. Expect “All 147 theorem reports and independent checks agree.” The [checker](check.py) matches each theorem to its report and allows only propext, Classical.choice and Quot.sound. It reconstructs both partial graphs, checks cut and equality costs and shift multisets, tests nonedge counts in the degree-3 and degree-7 cases, and enumerates all 37,780 even cycle partitions without fixed points on 56 labels. See [check.log](check.log).

For page checks run `PAGES=1 sh replay.sh` with PyMuPDF 1.26.6, fonttools 4.61.1 and DejaVu Sans regular, bold and mono fonts at /usr/share/fonts/truetype/dejavu or set DEJAVU to that directory. [render.py](render.py) uses the Han font bundled with PyMuPDF. It renders both manuscripts and compares their 50 pixel digests at 144 dpi with [visual.log](visual.log). Pixel checks depend on identical fonts and rasterizer versions.
