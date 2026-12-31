# Study 878 · Two fifteens at a shared receiving edge

[入口 · Overview](../../papers/878.md) · [中文](ZH.md) · [English](EN.md) · [中文 PDF](ZH.pdf) · [English PDF](EN.pdf) · [Archive](proof.zip) · [Digest](proof.zip.sha256)

假设存在 57 度直径二摩尔图。在同一开放分量使用的同一个五圈上，若两条重 15 的边均以长端接触同一条边，则该接收边的本色权重至少为 39。若全图没有彼得森副本，分量与支撑边的关联数至多为 474,921,720。尚未证明权重 39 可以取到，也未证明彼得森副本数无条件为正。

## Scope and dependencies

This AI-assisted working paper builds on [872](../../papers/872.md), [873](../../papers/873.md), [874](../../papers/874.md), [875](../../papers/875.md), [876](../../papers/876.md) and [877](../../papers/877.md). It has not been peer reviewed.

* Sections 2–10 force two distinct neighbours outside both sets of indices. They bound the external row cost and exclude simultaneous inner totals of ten under the low-weight hypothesis.
* Sections 11–18 compare row and column readings at both crossings. The remaining row budgets fail by a host triangle or an insufficient number of arcs. The receiver weight bound improves from 36 to 39.
* Sections 19–30 introduce marks in heavier tables and score labels on all five bases. The transposition bound drops from 366 to 360 under the revised rule. The two-fifteen case with two twelves scores 359. Without Petersen copies, the cap on I improves by 5,373,732. Without hits either, the cap is 469,112,280.

## Verification

[Lean source](P878.lean) · [Axiom reports](build.log) · [Numerical checks](check.py) · [Results](check.log) · [Graph checks](examples.py) · [Results](examples.log)

* Frame tests local geometric constraints, including the nine forbidden crossing patterns. Budget derives the small row profiles and the cutoff on normalized data. Price and Global treat numerical implications and sums over lists of records.
* Section 32 identifies the inputs to the Lean theorems. The paper proves the passage to the coordinates and records, including the application of the two final geometric obstructions. The formal development does not start at the Moore axioms.
* The graph script checks short cycles directly and enumerates the row profiles. The scoring script checks the mark allocation, a relaxation of 759,375 five-edge words, the integer thresholds and the 33 Lean axiom reports. Surviving words do not certify host realizability.

## Reproduction

Use the Lean 4.19.0 release (Linux x86_64 commit 6caaee842e94), Python 3.12.16, a POSIX shell and sha256sum. Download the archive and its adjacent digest.

```sh
sha256sum -c proof.zip.sha256
python3 -m zipfile -e proof.zip replay878
cd replay878
sh replay.sh
PAGES=1 sh replay.sh
```

[replay.sh](replay.sh) checks [SHA256SUMS](SHA256SUMS), recompiles and rechecks the data in an empty temporary directory and compares three logs byte for byte. The axiom audit permits only propext, Classical.choice and Quot.sound. Normal replay requires no network or Mathlib. The optional last command also regenerates both PDFs via [render.py](render.py) and compares 66 RGB page digests at 144 dpi with [visual.log](visual.log). This uses PyMuPDF 1.26.6, fonttools 4.61.1, DejaVu Sans, Sans Bold and Sans Mono and PyMuPDF's bundled Chinese font. Set DEJAVU to the font directory if required. Other fonts or releases may change the pixel digests.
