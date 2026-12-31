# Study 874 · Joint pentagon counts and bounds on large flip components

[论文入口 · Overview](../../papers/874.md) · [中文](ZH.md) · [English](EN.md) · [中文 PDF](ZH.pdf) · [English PDF](EN.pdf) · [Archive](proof.zip) · [Digest](proof.zip.sha256)

假定存在 57 度直径二摩尔图，六圈翻转图中的开放分量至少有 760 个状态。若没有彼得森副本，则分量总数至多为 3,503,500，分量与原图边的关联总数至多为 537,857,320。尚未证明这两个限制不能同时成立。

## Results and scope

This AI-assisted working paper builds on [Study 872](../../papers/872.md) and [Study 873](../../papers/873.md). It has not been peer reviewed. All assertions about a degree-57 Moore graph assume one exists. The improved component floor, the global incidence inequality and the two bounds for a designated large component are conditional on that host model. There is no unconditional positive lower bound here.

[Source](P874.lean) and [axiom reports](build.log) cover 39 theorems over Lean Std.

* Sections 5, 9, 12 and 18 use the adjacency equivalence, the return identity for intertwining maps, separation of meeting points, the fifteen-position incidence proof and the obstruction to two alternating assignments. The structures in the code specify the input adjacencies and separations.
* Sections 14–16 use a kernel check on six edge types. Five.joint and Five.localSum sum scores on records with specified cardinalities and an allocation identity. Scores are 10, 8, 6 and 5 for weights 12, 15 or 18, 20 through 23, and 24 or more respectively.
* Sections 17 and 19–21 use largest, componentFloor and allComponents. Interior collects the degree, expansion and marking conditions in the branch without degree four or weight twelve. The shell branch uses lower bounds on the support size and degree sum and the score records.
* Section 23 distinguishes these proofs from the remaining mathematical arguments. The host-to-record construction, small-table reductions, geometric propagation and subtraction, score allocation, charging, and the exclusion of the six-regular order-37 case are supplied on paper. The main results have no end-to-end Lean proof from the Moore axioms.

## Independent checks

[check.py](check.py) audits all theorem reports, enumerates 32,768 ordered words using separate periods five and six, checks the fixed-point budget and recomputes integer thresholds. See [check.log](check.log).

[examples.py](examples.py) explores partial graphs with four, five and six columns, checks the antipodes and chords, and tests corner transport on a degree-seven graph and three partial matching systems. See [examples.log](examples.log). The small graph constructions adapt the series code in [Study 873](../873/examples.py). These experiments do not assert extension to degree 57.

## Reproduction

Use the Lean 4.19.0 release (Linux x86_64 commit 6caaee842e94), Python 3.12.16, a POSIX shell and sha256sum. Download the archive and its adjacent digest.

```sh
sha256sum -c proof.zip.sha256
python3 -m zipfile -e proof.zip replay874
cd replay874
sh replay.sh
PAGES=1 sh replay.sh
```

[replay.sh](replay.sh) checks [SHA256SUMS](SHA256SUMS), recompiles and rechecks the data in an empty temporary directory and compares three logs byte for byte. The axiom audit permits only propext, Classical.choice and Quot.sound. Normal replay requires no network or Mathlib. The optional last command also regenerates both PDFs via [render.py](render.py) and compares 48 RGB page digests at 144 dpi with [visual.log](visual.log). This uses PyMuPDF 1.26.6, fonttools 4.61.1, DejaVu Sans, Sans Bold and Sans Mono and PyMuPDF's bundled Chinese font. Set DEJAVU to the font directory if required. Other fonts or releases may change the pixel digests.
