# Study 853 · 真实运输的三元组权重上界

Zijia Zhang · 2026-12-30 · AI 辅助研究稿，未经同行评审 · AI-assisted working paper, not peer reviewed

[中文](ZH.md) · [English](EN.md) · [中文 PDF](ZH.pdf) · [English PDF](EN.pdf) · [Lean 4](P853.lean) · [构建记录](build.log) · [复算记录](check.log) · [逐页像素摘要](visual.log)

## 阅读与核验

第1至5节证明两个绝对上界和一个联合界。第6至13节分类少量奇运输可能产生的符号模式，第14节证明全偶表分支中更大的数量缺口。第15节解释为什么这些上界仍不能排除零彼得森副本。面按无序三元组计一次，O 计奇置换面，和第852篇的同名字母含义不同。

Lean 对有限循环、局部扩张记录、表与三元组之间的换序等式进行推导。两个主上界不依赖后半篇的稀疏矩阵分类。分类的几何输入需要结合正文阅读，尚无从强正则图定义开始的端到端形式化证明。

## Reproduction

Run in the extracted archive or the study directory. Use Lean 4.19.0, Python 3.12, POSIX utilities and sha256sum. The mathematics needs no Mathlib, solver, third-party Python packages or network access.

```sh
sh replay.sh
```

The script checks SHA256SUMS, compiles the Lean source in a fresh directory, runs the independent checker and compares both logs. The file proof.zip.sha256 in the repository records the digest of the archive. The archive has no nested directory.

For the optional PDF rebuild and comparison of raw RGB digests for all 34 pages at 144 dpi run `PAGES=1 sh replay.sh`. Reference versions are PyMuPDF 1.26.6 and fonttools 4.61.1. Set DEJAVU if the directory with DejaVuSans.ttf, DejaVuSans-Bold.ttf and DejaVuSansMono.ttf differs from the Debian default. Font and renderer versions affect these digests.

## What the kernel proves

| Lean declarations | Scope and inputs |
| --- | --- |
| cycleTotals, evenCycleLimit, clippedCycle, fromCycles | Count the 2-cycles and even lengths of a supplied deranged cycle list of mass 54. The sign uses the parity of the number of even lengths. |
| fourSigns, signedExtension, fanCover, Face.charge | Six pair bits give even total face parity. An odd face has a supplied list of 2917 extensions with the three incidence bounds. |
| Row.rounded, faceTotals, rowTotals | Sum the weight, cycle and rounding inequalities on finite lists. |
| Census.faceCount, Census.budget, Census.absolute | Given the row budgets, the Petersen incidence count and reindexing of flags for arbitrary weights, derive the weighted fan bound, joint inequality, both absolute constants and incompatible equalities. |
| dichotomy, supportBound, latinElim | Check the low/high split from the multiplicity bound, the support estimate and binary elimination given the central and Latin identities. |
| parityNeighborhood, splitDegree, coverEdge, privateRows, columnPrice, twoCentres | Check the moment inequalities, small-cover arithmetic and the reconstruction identity when private rows are supplied. |
| classify, oddPenalty, positiveBounds | Sparse supplies the high-pair counts and, for small nonempty support, the cover data and star interpretation. Theorems derive the remaining candidate counts and numerical gains. |
| centralZero, activeRoots, outsideZero, noSmallEven, evenAlternative | Check bit cancellation and the all-even numerical alternative given the cut and support implications of Section 14. |
| zeroRow, correctionCount | Consequences under the table dichotomy and the Petersen budget. |

The manuscript supplies the construction of the graph records, the clean-extension counts, the at-most-two charging multiplicity, switching, the Latin square, the existence of the cover, the two-star geometry and the all-even cut argument. The Lean proofs do not construct the hypothetical graph or derive these inputs directly from adjacency. In particular, equality and attainability are distinct questions.

## Independent checks

The checker enumerates the 56,224 partitions of 54 without ones and computes the best all-even row gain by integer dynamic programming. It constructs the Petersen and Hoffman–Singleton graphs from adjacency rules and checks all independent triples. The Latin-square swap term is retained for orders 2 and 6, unlike order 56. Separate synthetic two-star tests check the counting formula on the two small graphs. They do not realize those signs as matching data. The axiom audit allows only propext, Classical.choice and Quot.sound in Lean reports.
