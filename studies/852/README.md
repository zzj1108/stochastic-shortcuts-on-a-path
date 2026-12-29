# Study 852 · 修正表上界与全偶分支的秩约束

Zijia Zhang · 2026-12-30 · AI 辅助研究稿，未经同行评审 · AI-assisted working paper, not peer reviewed

[中文](ZH.md) · [English](EN.md) · [中文 PDF](ZH.pdf) · [English PDF](EN.pdf) · [Lean 4](P852.lean) · [构建记录](build.log) · [复算记录](check.log) · [逐页像素摘要](visual.log)

## 阅读顺序

第 2–3 节是适用于两个分支的修正表上界。第 4–11 节研究全偶分支。第 12 节与前作合并并给出仍未排除的情形。第 13 节说明机器证明的范围。结论依赖文中列明的前作输入。没有从宿主图定义开始的全链条机器证明。

## Reproduction

Use the extracted proof archive or this directory. The mathematical checks require Lean 4.19.0, Python 3.12, POSIX tools and sha256sum. No Mathlib, network, solver or third-party Python modules are needed for that step.

```sh
sh replay.sh
```

The script verifies SHA256SUMS and then rebuilds in a fresh directory from the Lean source and checker. It compares both resulting logs. The separate repository file proof.zip.sha256 records the archive digest.

To rebuild the PDFs and compare all 28 raw RGB page hashes at 144 dpi, run `PAGES=1 sh replay.sh`. The reference renderer uses PyMuPDF 1.26.6 and fonttools 4.61.1. Set DEJAVU to the directory containing DejaVuSans.ttf, DejaVuSans-Bold.ttf and DejaVuSansMono.ttf if it differs from the Debian default. Font or renderer versions can change the hashes.

## Proof boundary

| Declaration | Scope |
| --- | --- |
| globalUpper | Sums table capacities given the incidence and packing deletion inequalities |
| jump, rowResidue, parityCharge | Correction residues, local parity and clipped costs |
| smallRemainder, outside | Numeric exclusions for the component split and permutation deletion |
| negQuad, testLower, series | Discriminant and transfer from Input to the degree tails |
| check1, check2, check3, seed2, seed12 | Kernel evaluation of 278 integer certificates |
| costs, accounting, ladder | Finite list aggregation and the three branch bounds from Ledger |
| rankConsequences, combine, zeroEnd, twoBranches | Conditional count inequalities and the combined zero-copy tests |

In the source, Input supplies the existence of a nonnegative quadratic evaluation if a threshold fails. Sections 4–8 justify that implication on paper. In particular the host representation, lower rank estimate, extraction of distinct endpoints, mixing and polynomial interpolation are not derived in Lean from an SRG structure. Ledger also uses the degree and incidence laws described in the paper.

## Reading the certificates

Each Test stores the cutoff k, target j count, and integers L, a, b, d for the three rational multipliers L/d, a/d and b/d. Each Block stores the inclusive upper endpoint of the support interval. The lower endpoint is one more than the previous stop after the initial endpoint in the scan. All records are embedded in P852.lean. No floating-point optimization is needed to verify them.

The independent checker reads those parameters and uses integer square roots directly in the inequality of Section 7. It exhausts the center counts, verifies all 23 proper closed subsets through a fixed Petersen vertex, and tests two upper bounds on 2,401 abstract signed face assignments. The tests do not construct a degree-57 instance.
