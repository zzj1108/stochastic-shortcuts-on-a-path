# Study 880 · Giant flip components and far-pair colours

[入口 · Overview](../../papers/880.md) · [中文](ZH.md) · [English](EN.md) · [中文 PDF](ZH.pdf) · [English PDF](EN.pdf) · [Archive](proof.zip) · [Digest](proof.zip.sha256)

假设存在 57 度直径二摩尔图。若一个翻转分量外至多有一百万个六圈，该分量必须覆盖所有顶点，且至多两条边的权重低于 597。漏掉一条边，就有至少 2,492 个彼得森副本经过它。尚未证明这样的大分量或漏边必然存在。

## Results and dependencies

All assertions about degree 57 are conditional on a Moore host of diameter two. Counts of Petersen copies use vertex sets. This is an AI-assisted working paper without peer review.

* [872](../872/EN.md) and [873](../873/EN.md) supply the flip conventions, the divisibility of orders by ten and the edge grid. [879](../879/EN.md) gives the comparison bound in Section 24.
* Sections 2–11 derive 12w(e) ≤ N for any union of open components. Eighteen distinct points at each state have all their induced edges in the support. The argument also bounds the vertex loads.
* Sections 12–18 count ordered edge pairs. For three distinct edges of total weight W in an open family, the number δ of states outside it satisfies δ + 4W ≥ 1,007,160. This holds without assuming zero Petersen copies.
* Sections 19–26 use a combination of the core and leg matrices. For any union of components, the variance over base edges of the fraction of far partners in the union is at most (639/2464)ρ(1−ρ), where ρ is the fraction of all states in that union. Missing edges need not exhaust the complement of the support.
* Section 27 describes the surviving one-colour numerical case. The results do not prove that a Petersen copy must exist.

## Verification

[Lean source](P880.lean) · [Axiom reports](build.log) · [Numerical checks](check.py) · [Results](check.log) · [Graph checks](examples.py) · [Results](examples.log)

The 52 Lean theorems are conditional implications. Section 28 gives the scope. The namespace is S880.

| Namespace | Checked deduction | Inputs remaining on paper |
| --- | --- | --- |
| Frame | Distinct second insertions, forced chords and directed multiplicity | Induced initial chart and prescribed meetings |
| Load | Local packing, sums over rows, edge and vertex bounds, complement inequalities | Identifying rows with actual states and counting paths by reversal |
| Three, Bridge | Summation on one common copy list, omission and three-edge thresholds | Flip count records, closed contributions and pair caps |
| Energy | List Cauchy, centred scalar reduction, variance and missing-edge bounds | Gram table, matrix identities, signed cross-term inequality and graph-to-moment construction |

The independent graph checks enumerate 49 partial charts and simulate their paths with fresh meetings when needed. They check 225 ordered pairs in Petersen and 30,625 ordered pairs in the degree-seven Moore graph. These checks do not construct a degree-57 graph.

## Reproduction

Use the Lean 4.19.0 release (Linux x86_64 commit 6caaee842e94), Python 3.12.16, a POSIX shell and sha256sum. Download the archive and its adjacent digest.

```sh
sha256sum -c proof.zip.sha256
python3 -m zipfile -e proof.zip replay880
cd replay880
sh replay.sh
PAGES=1 sh replay.sh
```

[replay.sh](replay.sh) checks [SHA256SUMS](SHA256SUMS), recompiles and rechecks the data in an empty temporary directory and compares three logs byte for byte. The axiom audit permits only propext, Classical.choice and Quot.sound. Normal replay requires no network or Mathlib. The optional last command also regenerates both PDFs via [render.py](render.py) and compares 56 RGB page digests at 144 dpi with [visual.log](visual.log). This uses PyMuPDF 1.26.6, fonttools 4.61.1, DejaVu Sans, Sans Bold and Sans Mono and PyMuPDF's bundled Chinese font. Set DEJAVU to the font directory if required. Other fonts or releases may change the pixel digests.
