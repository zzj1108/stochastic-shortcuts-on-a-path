# Study 870 · Verification and data

[研究稿入口 · Overview](../../papers/870.md) · [中文](ZH.md) · [English](EN.md) · [中文 PDF](ZH.pdf) · [English PDF](EN.pdf) · [proof.zip](proof.zip) · [Digest](proof.zip.sha256)

本轮分开检验了局部反例、联合强制和全图计数。局部图无法代表完整摩尔图。全图结论给出识别已有副本的方法，仍容许副本数为零。核心引理及数值核验已在 Lean 中通过。从图公理到完整结论的若干组合论步骤由正文给出证明。有限例子的完整图枚举另由 Python 完成。

## Formal scope

[P870.lean](P870.lean) imports Std. [build.log](build.log) contains the axiom report for each of 66 named theorems. No external solver is used. The source develops the following steps.

- Layer.truePass, twoByTwo, only, crossing and detect prove soundness and local forcing. The type Layer models the children only. A rooted copy is represented by six distinct children, three distinct branch labels and their prescribed cycle. The root and parents are implicit. The earlier local lemmas need no diameter assumption.
- Layer.transport, collision and shadow use the branch matchings. Full supplies a common neighbour for a nonedge in distinct branches where needed. In shadow the output is a list of b+1 actual false cells with distinct branch labels.
- Polynomial checks the finite comparisons in Sections 12–14 by kernel reduction. Count.budget16 through budget22 consume the event bounds, and detect16 through detect22 use the two charged rows. Count.globalBounds aggregates per-incidence inequalities. Count.claw20, rootLoss, capacity, tenRoots, transpose, fewMisses and cover handle rounding, the failure fraction, and coverage in a finite table given the per-copy product bound.
- Data.forced3 through forced14 verify the 1,956 short paths, 24 conflicts and crossed entries using packed integers. The checks exclude every unlisted choice. Exact candidate sets and existence of legal examples are checked separately.

The manuscript gives the construction from graph axioms, the interpretation of the polynomial encoding, the correspondence between events, incidences and lists, and the sampling, independence and double-counting arguments. These steps are outside the Lean proof. The formal checks do not establish existence of a degree 57 graph, a positive minimum number of Petersen copies, or extendibility of any example.

## Files and conventions

[old.txt](old.txt) is the [Study 868 matching file](../868/matchings.txt) from commit 4449ef9405d40719d15bbdd754ee068b53d10a01. [joins.txt](joins.txt) is the [Study 869 attachment file](../869/joins.txt) at commit 116dee717817e4ea2424fe73e7d4a04a158bba44. The verifier pins both input hashes. Rows start at zero. A permutation lists images in the alphabet `0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrst`.

Each old block starts with m, b and a colour word, followed by matching lines for pairs i<j in lexicographic order. Here b is the number of old branches. The joins header gives m, b, h, p, q, r, s in the order used in Study 869. Then come b maps from U to the old branches in order, b from V, and the final U to V map.

[trials.txt](trials.txt) contains one block for each m from 3 through 14.

1. The first line gives m, side (0 for U, 1 for V), and the cyclic list in Section 2. Apply this edit only to the escape example.
2. The next line gives h, p, q, r, s, g, a, d, i, j, k for Section 6. Return to the original Study 869 maps. The following line replaces the V to k map. Next come b maps from W to old branches in order.
3. The next two lines are the U to W and V to W maps in the joint completion. Retain the original U to V map. The final two lines give alternative U to V and U to W maps for separate tests.

[graphs.py](graphs.py) checks the six graphs per block using the all-root enumeration in Section 18. [graphs.log](graphs.log) gives the counts. The four single-pair tests keep the third attached branch. [encode.py](encode.py) packs six-bit matching entries and two four-bit path labels per excluded cell, low index first. [check.py](check.py) matches the generated records to the source, audits declarations and recomputes all seven bounds using coefficient vectors. See [check.log](check.log). Search code is unnecessary to verify the witnesses.
## Reproduction

Use the Lean 4.19.0 release (Linux x86_64 commit 6caaee842e94), Python 3.12.16, a POSIX shell and sha256sum. Download the archive and its adjacent digest.

```sh
sha256sum -c proof.zip.sha256
python3 -m zipfile -e proof.zip replay870
cd replay870
sh replay.sh
PAGES=1 sh replay.sh
```

[replay.sh](replay.sh) checks [SHA256SUMS](SHA256SUMS), recompiles and rechecks the data in an empty temporary directory and compares three logs byte for byte. The axiom audit permits only propext, Classical.choice and Quot.sound. Normal replay requires no network or Mathlib. The optional last command also regenerates both PDFs via [render.py](render.py) and compares 40 RGB page digests at 144 dpi with [visual.log](visual.log). This uses PyMuPDF 1.26.6, fonttools 4.61.1, DejaVu Sans, Sans Bold and Sans Mono and PyMuPDF's bundled Chinese font. Set DEJAVU to the font directory if required. Other fonts or releases may change the pixel digests.
