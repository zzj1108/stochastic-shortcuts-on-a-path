# Study 873 · Edge balance and pentagon parity for hexagon flips

[论文入口 · Overview](../../papers/873.md) · [中文](ZH.md) · [English](EN.md) · [中文 PDF](ZH.pdf) · [English PDF](EN.pdf) · [Archive](proof.zip) · [Digest](proof.zip.sha256)

给定假想的 57 度直径二摩尔图，第 872 篇的开放分量阶数下界由 270 提高到 600。不同分量对同一个五圈的 55 个标号共同分配，给出逐边的条件下界。尚未证明十点分量必然存在。

## Formal and mathematical scope

This is an AI-assisted working paper, not peer reviewed. [Study 872](../../papers/872.md) supplies the flip and window model, the basic support bound and the four-branch structure. All numerical conclusions about a degree-57 Moore graph assume one exists.

[P873.lean](P873.lean) is self-contained over Std. [build.log](build.log) records the foundational dependencies of all 43 theorems. See Section 23 in the paper for scope.

* Small enumerates normalized stars, filters 75 candidates for the remaining map in each of three cases, and certifies the unique surviving table. In the code, a directed arc from i to j uses bit 5i+j. Each map stores both a mask and its transpose. The checks use kernel reduction.
* Plane proves the remaining obstruction from the specified incidences, including the requirement for an actual replacement in one of the four rows. It proves the two geometric blocking rules and separates the fifteen new meeting points in the five-row case under the stated contact hypotheses.
* Ledger derives the odd-cell cost from the row conditions of Sections 20–21. Incidence checks equality of sums for partitions of a common edge list. Its edgeCapacity theorem uses a permutation of the entries between the component and pentagon lists, 3,136 columns in the latter accounting, 55 labels per pentagon, and four fixed incidences per copy. The code also checks the aggregate excess inequality and the numerical steps of the 600 bound.
* The identification of these lists in the host, the geometric reductions to small tables, propagation to the external vertices, the no-double-counting argument and the assembly of the component bound are supplied on paper. A single formal derivation of the main results starting from the Moore graph axioms is still outstanding.

## Independent finite checks

[check.py](check.py) audits the axiom reports, counts all ordered stars on a five-symbol alphabet and checks integer inequalities. See [check.log](check.log).

[examples.py](examples.py) enumerates labelled tables directly by row pairs without using the three normal forms. For each active row count and column count it prints the table count, the number surviving the row-side replacement test and a histogram indexed by weight and test result. True means the necessary test does not reject the table. It also explores flips on the 21- and 25-point partial structures and audits all 175 edges of a degree-seven Moore graph using the construction from [Study 870](../870/small.py). Results are in [examples.log](examples.log). These finite tests do not demonstrate extension to degree 57.

## Reproduction

Use the Lean 4.19.0 release (Linux x86_64 commit 6caaee842e94), Python 3.12.16, a POSIX shell and sha256sum. Download the archive and its adjacent digest.

```sh
sha256sum -c proof.zip.sha256
python3 -m zipfile -e proof.zip replay873
cd replay873
sh replay.sh
PAGES=1 sh replay.sh
```

[replay.sh](replay.sh) checks [SHA256SUMS](SHA256SUMS), recompiles and rechecks the data in an empty temporary directory and compares three logs byte for byte. The axiom audit permits only propext, Classical.choice and Quot.sound. Normal replay requires no network or Mathlib. The optional last command also regenerates both PDFs via [render.py](render.py) and compares 48 RGB page digests at 144 dpi with [visual.log](visual.log). This uses PyMuPDF 1.26.6, fonttools 4.61.1, DejaVu Sans, Sans Bold and Sans Mono and PyMuPDF's bundled Chinese font. Set DEJAVU to the font directory if required. Other fonts or releases may change the pixel digests.
