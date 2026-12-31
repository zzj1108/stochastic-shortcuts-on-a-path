# Study 877 · Petersen copies at a shared receiving edge

[入口 · Overview](../../papers/877.md) · [中文](ZH.md) · [English](EN.md) · [中文 PDF](ZH.pdf) · [English PDF](EN.pdf) · [Archive](proof.zip) · [Digest](proof.zip.sha256)

在假想的 57 度直径二摩尔图中，单张权重为 18 的开放表就能强制三个不同的诱导彼得森副本。若同一开放分量在同一个五圈上有两条轻边以长端共用接收边，混合 15 与 18 的接法不可能，双 18 要求接收边权重至少为 38，双 15 至少为 36。第 876 篇的三个 394 分取等模式中，只剩双 15 未排除。本文没有证明彼得森副本数无条件为正。

## Scope and dependencies

This AI-assisted working paper builds on [872](../../papers/872.md), [873](../../papers/873.md), [874](../../papers/874.md), [875](../../papers/875.md) and [876](../../papers/876.md). It has not been peer reviewed.

* Sections 2–6 construct three induced Petersen copies on a common claw from the period-six table. If P counts copies and W₁₈ counts open incidences of weight 18, then W₁₈ ≤ 180P.
* Sections 7–17 compare the two actual matchings on a common receiver. Two eighteens force six distinct copies. Their receiver scores only 34 in Study 876, giving at most 374 in the old equality pattern. Two fifteens force long orbits on two different pentagons within two switches. We do not know whether the latter configuration extends to a Moore graph.
* Sections 18–30 redistribute scores, reducing the transposition ceiling from 394 to 366. With no Petersen copies, the component–support edge incidence count I is at most 480,295,452. If the hit count M of Section 29 also vanishes, the cap becomes 473,905,068. These are conditional upper bounds.

## Verification

[Lean source](P877.lean) · [Axiom reports](build.log) · [Numerical checks](check.py) · [Results](check.log) · [Graph checks](examples.py) · [Results](examples.log)

* Six.three proves induced embeddings and disjointness off the common claw in a simple triangle-free graph with a specified 22-point frame. The mixed obstruction uses the two indicated edges and uniqueness of a match in a column.
* Five.propagate, Five.triangle and Five.twoFresh check the local steps. Five.receiver proves the budget bound for the stated link records. Global.ledger and Global.thresholds operate on specified score and incidence data. Section 32 lists the geometric and counting inputs supplied by the paper. The Lean file does not derive every input from the Moore graph axioms.
* The independent row count rules out all four remaining low-weight profiles after the two-column test. The separate five-edge relaxation checks 537,824 words. The 33- and 41-vertex graph tests concern only the prescribed edges. A surviving word or a partial graph is insufficient to certify realizability.

## Reproduction

Use the Lean 4.19.0 release (Linux x86_64 commit 6caaee842e94), Python 3.12.16, a POSIX shell and sha256sum. Download the archive and its adjacent digest.

```sh
sha256sum -c proof.zip.sha256
python3 -m zipfile -e proof.zip replay877
cd replay877
sh replay.sh
PAGES=1 sh replay.sh
```

[replay.sh](replay.sh) checks [SHA256SUMS](SHA256SUMS), recompiles and rechecks the data in an empty temporary directory and compares three logs byte for byte. The axiom audit permits only propext, Classical.choice and Quot.sound. Normal replay requires no network or Mathlib. The optional last command also regenerates both PDFs via [render.py](render.py) and compares 66 RGB page digests at 144 dpi with [visual.log](visual.log). This uses PyMuPDF 1.26.6, fonttools 4.61.1, DejaVu Sans, Sans Bold and Sans Mono and PyMuPDF's bundled Chinese font. Set DEJAVU to the font directory if required. Other fonts or releases may change the pixel digests.
