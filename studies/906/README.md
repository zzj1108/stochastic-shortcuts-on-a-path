# Study 906 · Binary rank and five matching tables

[研究入口](../../papers/906.md) · [中文](ZH.md) · [English](EN.md) · [中文 PDF](ZH.pdf) · [English PDF](EN.pdf) · [Reproduction archive](proof.zip) · [Digest](proof.zip.sha256)

## Main bounds

Assume a degree-57 Moore graph of diameter two. Study 905 showed that the parity of the exterior turn at a pentagon is the sum of its five table marks modulo two. We use its nonedge identity to show that **every vertex cover after arbitrary simultaneous local switches needs at least 793 distinct host vertices**. We also show that the inactive neighbours private to two different active roots span at most one edge between their two groups. At least **98 roots** have an even triple and at least **47,288 tables** contain an even row.

| Count | [Study 905](../905/EN.md) | Study 906 |
|---|---:|---:|
| E, rooted triples with even permutation | ≥ 22,746 | **≥ 43,616** |
| S, rooted triples with a single 56-cycle | ≤ 95,072,254 | **≤ 95,051,384** |
| R, odd pentagons with at least 274 single rows among 275 | ≤ 56,552,056 | **≤ 56,536,832** |
| J, total single rows over odd pentagons, with repetitions | ≤ 15,689,400,726 | **≤ 15,688,231,656** |
| 4H + 7L + 300P in the track notation of [Study 904](../904/EN.md) | ≥ 12,857,207,936 | **≥ 12,857,541,856** |

The earlier bounds 3S ≤ 715Z and J ≤ 275Z remain valid for the number Z of odd pentagons. The results do not preclude 275 single rows at one odd pentagon. They do not imply a positive lower bound on the Petersen count P or decide existence of the host. This is an AI-assisted working paper without peer review. No claim of priority is made.

## Verification map

[P906.lean](P906.lean) has **41 new theorem reports** in [new.log](new.log). The imported [P904.lean](P904.lean), [P905.lean](P905.lean) and [Bridge.lean](Bridge.lean) are unchanged from [Study 905](../905/README.md), contributing 73, 41 and 3 reports in [base.log](base.log), [build.log](build.log) and [bridge.log](bridge.log). The audit checks all 158 reports and permits only propext, Classical.choice and Quot.sound as axiom dependencies.

| Sections | Main formal deductions | Inputs supplied in writing |
|---|---|---|
| 2–6 | sandwich, switched | Study 905 sign law, incidence of tables with nonedges, rank and projection identities for the host, and the cut vectors. Plane.signs is an input |
| 7–11 | compress, remainder, blockBound, sliceBound, upper, lower, capacity, relax, pivotFloor | Laws lists binary matrix and dimension rules. Blocks records the maps made from the cover with zero padding. Slice supplies the independent restriction. Each Peel step supplies the actual vertex set counts, minimum degree comparison and two-level tree inequality |
| 12–14 | drop, starCost, linkCost, localBound, stars, evenCount | Minimum local representatives, link counts from isolating each branch, the star deletion records and the size of the union. Parity also uses the earlier census |
| 15–18 | sameRoot, onePath, crossImpossible, zeroSet, chords, activeFloor | Geometry uses the short-cycle laws and the entry equation when each direction has at most one witness. Counting the resulting exclusions and the active-neighbour moments gives the inputs of Private. In particular unique and exception are supplied at the aggregation step |
| 19–21 | convex, classBound, classSum, lost, fullUse, ringUse, tableUse, largeLoad, totals | Class sizes and rank bound from the even row relation, the decomposition into local matrices, counts of repeated good-table incidences and alignment of all objects in Data |
| 22 | score, trigger | Alignment from the earlier bridge. The extra strict upper bound required by trigger is open |

These are formal implications on explicit data. The theorem `crossImpossible` reasons about actual adjacency relations. The step from the bare graph axioms to all of the records is not formalized. In particular Lean does not derive every field of `Data` from a graph, nor does it construct a degree-57 example.

## Independent checks

[check.py](check.py) builds two smaller Moore graphs and computes formal marking spaces subject to both the entry equation and even local degrees. It checks the switched factorization 212 times, enumerates all 32,768 graphs supported on six named vertices inside a set of 57 and independently evaluates the deletion and counting inequalities. The smaller marking spaces test the algebra only. See [check.log](check.log).

## Reproduction

Use Lean 4.19.0, Python 3.12, a POSIX shell and sha256sum. Place the archive and digest together and run

```sh
sha256sum -c proof.zip.sha256
python3 -m zipfile -e proof.zip replay906
cd replay906
sh replay.sh
```

[replay.sh](replay.sh) verifies [SHA256SUMS](SHA256SUMS), compiles all four files without Mathlib in a fresh temporary directory and compares all five logs byte for byte. This needs no network access.

For page checks run `PAGES=1 sh replay.sh`. The [renderer](render.py) uses PyMuPDF 1.26.6, fonttools 4.61.1, DejaVu Sans, Sans Bold, Sans Mono and PyMuPDF's bundled Chinese font. Set DEJAVU to the font directory if needed. [visual.log](visual.log) has all 48 page digests at 144 dpi. Font versions can affect them.

