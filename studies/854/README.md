# Study 854 · 少量奇运输的结构与零值检验

Zijia Zhang · 2026-12-30 · AI 辅助研究稿，未经同行评审 · AI-assisted working paper, not peer reviewed

[中文](ZH.md) · [English](EN.md) · [中文 PDF](ZH.pdf) · [English PDF](EN.pdf) · [Lean 4](P854.lean) · [构建记录](build.log) · [复算记录](check.log) · [逐页摘要](visual.log)

## 读者指南

全偶表指每张表里奇置换的个数均为偶数。第1至9节研究这个分支。切换后用原图的负边记录三点运输的奇偶。小于 3,076,700 个奇面时，负边可以取空集或一个长五至九的圈。十一种带弦或无弦的圈给出十个正整数候选值。第10至11节给出修正表的判据和两项权重上界。第12至15节构造一张 56 阶拉丁方，指出零值情形仍需跨表限制。

Lean 在列明的计数、赋号和小矩阵输入上验证数值推导及有限计算。与真实强正则图的对应由正文论证。没有从强正则图定义开始的端到端机器证明。候选整数和单表模型均不代表已有 57 度实例。

## Reproduction

Extract the archive into an empty directory or use the repository directory. With Lean 4.19.0, Python 3.12, a POSIX shell and sha256sum run

```sh
sh replay.sh
```

The script verifies SHA256SUMS, compiles the source and runs the checker in a fresh temporary directory, and compares both logs. Compilation includes eleven signed-trace calculations in the Lean kernel and may take over a minute. No Mathlib, network, prebuilt solver results or third-party Python modules are required for these checks. The repository also records proof.zip.sha256 outside the archive.

To regenerate the two PDF files and compare all 34 raw RGB page digests at 144 dpi use `PAGES=1 sh replay.sh`. Reference versions are PyMuPDF 1.26.6 and fonttools 4.61.1. If necessary point DEJAVU to the directory containing DejaVuSans.ttf, DejaVuSans-Bold.ttf and DejaVuSansMono.ttf. Fonts or renderer versions can change these digests.

## Proof boundary

| Lean declarations | What is checked |
| --- | --- |
| minority, coneBound, minorityCut, cutSide, signingSize, noSkew | From the incidence and cut counts, bound a minimum signing and exclude the opposite-direction case. |
| edgePrice, hexFloor, firstCut through finalCut, reduce | From the degree and hexagon budgets, narrow the size, apply the parity-support alternative and exclude ten edges. |
| Trace.restrictPower, Trace.tally, Trace.calc0 through calc10 | Compute the small-block formula of Section 8 exactly on the eleven representatives using kernel reduction. |
| Trace.table, Trace.spectrum, lowSpectrum, separation | Determine the allowed values given the reduction, cycle representatives and trace identity. |
| phase, rowHigh, rowLow, rowSplit, correctionMass | Check binary equality of alternating readings and the local arithmetic for corrections. |
| switchPrice, midPrice, smallPrice, newWeights | Combine the pair budget and weighted inequalities of Study 853 with the improved positive threshold. |
| Example.seedSigns, seedCycles, allSquares, commutator, links | Check the seed parities, all 3080 squared-row images, the commutator equation and the specific links used for the generating argument. |

Reduction is a structure of hypotheses. The geometric derivation of those hypotheses, the Latin-square identity, the switch to symmetric signs, the cycle decomposition, the trace recurrence for general adjacency matrices, the exhaustiveness of the chord cases, and the alternating-group generation lemma use the written arguments. The kernel checks do not assert that a particular signing is realized by a Moore graph.

## Independent program

The checker expands the sixth-power trace difference by marking occurrences of a negative edge matrix and summing over cyclic runs. This differs from the telescoping recurrence used in Lean. It enumerates chord subsets, rejects triangles and quadrangles, and checks all 41 labelled cases. Artificial signings on the Petersen and Hoffman–Singleton graphs compare trace evaluation with direct triangle and hexagon counts. The three reading directions of the full Latin square are tested by direct enumeration. The program also checks every reported Lean axiom list against propext, Classical.choice and Quot.sound.
