# Study 875 · Three switches and three consecutive bases

[入口 · Overview](../../papers/875.md) · [中文](ZH.md) · [English](EN.md) · [中文 PDF](ZH.pdf) · [English PDF](EN.pdf) · [Archive](proof.zip) · [Digest](proof.zip.sha256)

在假想的 57 度摩尔图中，从一个五圈的三循环出发，若同一分量在该圈连续三条原图边上的权重都至多为 32，至少一条基边允许在三次换圈以内接上二循环。命中只说明轨道同属一个翻转分量。尚未证明彼得森副本必然存在。

## Mathematical scope

This AI-assisted working paper builds on [872](../../papers/872.md), [873](../../papers/873.md) and [874](../../papers/874.md). It has not been peer reviewed. The 32-vertex example verifies a single table. It is not a degree-57 Moore graph.

Sections 4–14 define switches, prove the local weight gap, identify the equality table and derive the obstruction on three consecutive edges. Sections 15–23 combine those results with a revised score budget. M counts distinct starting pentagons of cycle type 3¹ 2²⁶ with a transposition on another pentagon reachable in at most three switches on one fixed base. Neither a lower bound for I reaching the required thresholds nor an implication from mixing alone to a Petersen copy is proved.

## Lean and independent checks

[Source](P875.lean) · [Axiom reports](build.log) · [Integer checks](check.py) · [Results](check.log) · [Partial graphs](examples.py) · [Results](examples.log)

* Table proves identities for the supplied grid shifts and reversal, preservation of colour, distinct target positions and the alternative between a pair and further triples.
* Radius verifies the four-position obstruction and the expansion bound from line and confinement data. Swap checks the alternative meeting points, five odd tuples, the odd-cycle contradiction and a five-edge cap. Gap checks line totals and the exclusion of a triangle from a five-cycle.
* Sparse and Score prove inequalities from the small-table and weight hypotheses. Ledger and Local include the single-base versions. Cross.mainBound derives the final count including the 33,680,172 example from the score records.
* Section 25 separates these 63 checked theorems from the paper arguments that construct the tables, derive their shape and reachability constraints, identify the five swap tests in the host and prove score allocation. The results are not formalized end to end from host adjacency axioms.
* The independent Python programs compare actual partial-graph transport with the dart formula, check switch distances and all swap assignments, and test the five-edge rules and small arithmetic bounds. The code 99 in examples.log denotes an unreachable transposition. The first two example lines in check.log concerning mixing thresholds use the weaker single-base count. The following lines incorporate three consecutive bases.

## Reproduction

Use the Lean 4.19.0 release (Linux x86_64 commit 6caaee842e94), Python 3.12.16, a POSIX shell and sha256sum. Download the archive and its adjacent digest.

```sh
sha256sum -c proof.zip.sha256
python3 -m zipfile -e proof.zip replay875
cd replay875
sh replay.sh
PAGES=1 sh replay.sh
```

[replay.sh](replay.sh) checks [SHA256SUMS](SHA256SUMS), recompiles and rechecks the data in an empty temporary directory and compares three logs byte for byte. The axiom audit permits only propext, Classical.choice and Quot.sound. Normal replay requires no network or Mathlib. The optional last command also regenerates both PDFs via [render.py](render.py) and compares 52 RGB page digests at 144 dpi with [visual.log](visual.log). This uses PyMuPDF 1.26.6, fonttools 4.61.1, DejaVu Sans, Sans Bold and Sans Mono and PyMuPDF's bundled Chinese font. Set DEJAVU to the font directory if required. Other fonts or releases may change the pixel digests.
