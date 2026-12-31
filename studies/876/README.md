# Study 876 · Three switches on two adjacent bases

[入口 · Overview](../../papers/876.md) · [中文](ZH.md) · [English](EN.md) · [中文 PDF](ZH.pdf) · [English PDF](EN.pdf) · [Archive](proof.zip) · [Digest](proof.zip.sha256)

在假想的 57 度直径二摩尔图中，从五圈上的一个三循环出发，若它所在分量在该圈两条相邻边的权重均不超过 35，则至少一条边允许在三次换圈内接上另一个五圈的二循环。命中只说明两条轨道同属一个翻转分量。尚未证明彼得森副本的全局正下界。

## Scope and dependencies

This AI-assisted working paper builds on [872](../../papers/872.md), [873](../../papers/873.md), [874](../../papers/874.md) and [875](../../papers/875.md). It has not been peer reviewed.

* Sections 2–12 give a weight gap at a single missed base and the obstruction for two adjacent bases. The count of switches allows sliding within an orbit.
* Sections 13–22 score labels using the two ends of each edge. Without Petersen copies the component–edge incidence count is at most 514,087,028. With no successful extremal pentagons either it is at most 509,149,004. There is no matching lower bound here.
* Sections 23–27 additionally require that the open component in question carry exactly three labels on every pentagon it uses. Only in this case do we conclude that each support weight is 30 or at least 45, with at least 1,430 states in the component. An individual miss does not imply this hypothesis.

## Verification

[Lean source](P876.lean) · [Axiom reports](build.log) · [Numerical checks](check.py) · [Results](check.log) · [Table checks](examples.py) · [Results](examples.log)

* Gap checks near-row logic and the small line-count cases under the stated constraints. Adjacent.occupied derives the hole from the prescribed matches and rebasing rule. Adjacent.incompatible derives two forced swap edges and a violation of uniqueness from the supplied two-flip and column data. Adjacent.localMix combines this obstruction with the weight alternatives.
* Score checks single-end capacity, receiver bounds and five-edge estimates. Triple and Seven check parts of the pure case, including orientation, the trapped permutation and rounding. Ledger.incidence and Cross.mainBound sum the two bounds on lists of supplied records.
* All 51 theorem reports are audited. Sections 28–29 state the formalization boundary. Deriving the input records, transport and flip witnesses from the host, earlier classifications, the seven-column parity argument and the two incidence counts still require the paper proofs. The Lean file does not construct a Moore graph or certify the whole argument from adjacency axioms.
* The independent scripts check the 32-vertex partial table (99 denotes no path to a transposition), all sixty odd tuples, row profiles, hole patterns and seven-column pairings. The 248,832 price words form a relaxation, with symbol 59 denoting a receiver that uses the deductions. A maximizing word need not be realizable.

## Reproduction

Use the Lean 4.19.0 release (Linux x86_64 commit 6caaee842e94), Python 3.12.16, a POSIX shell and sha256sum. Download the archive and its adjacent digest.

```sh
sha256sum -c proof.zip.sha256
python3 -m zipfile -e proof.zip replay876
cd replay876
sh replay.sh
PAGES=1 sh replay.sh
```

[replay.sh](replay.sh) checks [SHA256SUMS](SHA256SUMS), recompiles and rechecks the data in an empty temporary directory and compares three logs byte for byte. The axiom audit permits only propext, Classical.choice and Quot.sound. Normal replay requires no network or Mathlib. The optional last command also regenerates both PDFs via [render.py](render.py) and compares 60 RGB page digests at 144 dpi with [visual.log](visual.log). This uses PyMuPDF 1.26.6, fonttools 4.61.1, DejaVu Sans, Sans Bold and Sans Mono and PyMuPDF's bundled Chinese font. Set DEJAVU to the font directory if required. Other fonts or releases may change the pixel digests.
