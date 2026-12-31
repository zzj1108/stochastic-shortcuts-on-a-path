# Study 879 · Support edges and hexagon counts in flip components

[入口 · Overview](../../papers/879.md) · [中文](ZH.md) · [English](EN.md) · [中文 PDF](ZH.pdf) · [English PDF](EN.pdf) · [Archive](proof.zip) · [Digest](proof.zip.sha256)

在假想的 57 度直径二摩尔图中，开放翻转分量至少用 117 条边，至少有 810 个六圈。同一开放分量在同一五圈上有双十五长端共用接收边时，该边至少重 40。本文给出关联数的全局下界，尚未推出彼得森副本必然存在。

## Results and dependencies

This AI-assisted working paper builds on [872](../../papers/872.md), [873](../../papers/873.md), [874](../../papers/874.md), [875](../../papers/875.md), [877](../../papers/877.md) and [878](../../papers/878.md). It has not been peer reviewed.

* Sections 2–12 use common support of edge pairs, a quadratic capacity bound and a count of unused far pairs. With I at most 100,000 a single component contains at least 2,644,784,040 of the 2,662,660,000 hexagons.
* Sections 13–22 exclude a 38-vertex support and constrain twenties at support degree six. Receiver charges give a floor of 810 states per open component including the case of eighteens. Thus 3,287,235 components suffice to force a Petersen copy.
* Sections 23–29 exclude three external rows at weight 39 and resolve all nine normalized records. A shared receiver of two fifteens at their long ends weighs at least 40 in the same open colour on that pentagon.
* Section 30 explains why the new bounds still permit zero Petersen copies at the level of numerical data.

## Verification

[Lean source](P879.lean) · [Axiom reports](build.log) · [Numerical checks](check.py) · [Results](check.log) · [Graph checks](examples.py) · [Results](examples.log)

Lean verifies deductions from matching, charge, degree, coverage and moment records. Section 32 details the division of work. The passage from the Moore axioms to the records, including the spectral argument at 38 and the counting of omission witnesses, is proved on paper. The scripts also check nine receiver budgets, 76 six-branch graphs and all 15,225 edge pairs of the degree-seven example. That graph supplies a test of the counting conventions only.

## Reproduction

Use the Lean 4.19.0 release (Linux x86_64 commit 6caaee842e94), Python 3.12.16, a POSIX shell and sha256sum. Download the archive and its adjacent digest.

```sh
sha256sum -c proof.zip.sha256
python3 -m zipfile -e proof.zip replay879
cd replay879
sh replay.sh
PAGES=1 sh replay.sh
```

[replay.sh](replay.sh) checks [SHA256SUMS](SHA256SUMS), recompiles and rechecks the data in an empty temporary directory and compares three logs byte for byte. The axiom audit permits only propext, Classical.choice and Quot.sound. Normal replay requires no network or Mathlib. The optional last command also regenerates both PDFs via [render.py](render.py) and compares 64 RGB page digests at 144 dpi with [visual.log](visual.log). This uses PyMuPDF 1.26.6, fonttools 4.61.1, DejaVu Sans, Sans Bold and Sans Mono and PyMuPDF's bundled Chinese font. Set DEJAVU to the font directory if required. Other fonts or releases may change the pixel digests.
