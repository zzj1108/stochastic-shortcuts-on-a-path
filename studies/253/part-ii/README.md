# 第 253 篇 · 第二部分 | Study 253 · Part II

**三维射影空间参数下点线设计的平面数最优间隙**  
**A sharp gap in the plane count for the parameters of PG(3,q)**

Zijia Zhang · 2027-01-02 · AI-assisted working paper · 未经同行评审

[第一部分 · Part I](../../../papers/253.md) · [第二部分入口 · Part II](../../../papers/253-II.md) · [中文](ZH.md) · [English](EN.md) · [中文 PDF](ZH.pdf) · [English PDF](EN.pdf) · [Lean](Gap.lean) · [复现包 · ZIP](proof.zip) · [SHA-256](proof.zip.sha256)

## 结论与边界

令 $q\ge2$ 为整数，$r=q^2+q+1$，$v=q^3+q^2+q+1$。在每对不同点唯一确定一条直线的 $2$-$(v,q+1,1)$ 设计中，记所有对连线封闭的 $r$ 点集的数量为 $N$。则

$$
N=v\quad\text{or}\quad N\le v-2q^2=q^3-q^2+q+1.
$$

对每个素数幂，结合 Jungnickel 的定理 2.3 与命题 2.4，非经典设计的最大平面数恰为第二个端点。本稿处理其命题 2.4 后所提问题的三维情形。高维情形、所有取等设计的分类及 57 度摩尔图的存在性均不在结论之内。

## Literature and scope

D. Jungnickel, [Characterizing Geometric Designs, II](https://doi.org/10.1016/j.jcta.2010.05.004), J. Combin. Theory Ser. A 118 (2011), 623–633. The [author’s preprint, §2](https://opus.bibliothek.uni-augsburg.de/opus4/files/1342/mpreprint_09_036.pdf) defines hyperplanes precisely as closed sets of replication size. Here that size is r. The question immediately after Proposition 2.4 asks whether the nonclassical construction is optimal. Remark 2.7 explains the earlier binary case.

The result proved here is the upper bound for n = 3 and all integer orders q ≥ 2 whenever the design exists. Theorem 2.3 and the example in Proposition 2.4 supply the interpretation as a sharp maximum for prime powers. The formal proof below covers the gap. Section 4 gives a separate mathematical check of the construction. A search of publicly indexed literature, including searches by title, later citations, hyperplane counts and nonclassical PG designs, found no earlier proof for all q in dimension three. Coverage is incomplete. No priority is claimed.

## Formal verification

[Gap.lean](Gap.lean) contains the entire argument in one file with a single Mathlib import. It has no dependency on Part I. The type `PlaneGap.Design` requires q ≥ 2, the point and line sizes, existence and uniqueness of joins, and **both directions** of the definition of the plane family. Neither a field nor an additional geometric hypothesis is required.

| Lean declaration in PlaneGap.Design | Role |
|---|---|
| `hit`, `meet`, `lineCap`, `pointCap`, `lineSum` | Incidence facts and the line sum |
| `witness` | Noncollinear transversal associated to each missing line |
| `localGap`, `gapAt` | Two simultaneous bounds along an extremal deficient line |
| `gap`, `nonfull` | General dichotomy and explicit upper bound |
| `seven` | 400 or at most 302 |

**Checked run.** Load Gap.lean in [Lean Web](https://live.lean-lang.org/) using MathlibDemo with Lean 4.38.0-rc2. The [Infoview transcript](verification.txt) records zero errors and warnings. The five reports list only `propext`, `Classical.choice` and `Quot.sound`.

**Local replay.** With Elan, Git and Python 3 available, run the following from this directory or the unpacked proof archive.

```sh
lake update
lake exe cache get
lake env lean Gap.lean
python3 examples.py
```

The included Lake configuration pins a Mathlib revision with the same Lean toolchain. The web editor did not expose its exact Mathlib commit. The local Lake replay is provided for reproduction and was not the route used for the recorded Lean check.

## Independent checks on the examples

[examples.py](examples.py) uses the Python standard library. It constructs both designs at each order, checks every pair, and counts planes using connected components on the affine points for each line at infinity. Each vertex has q² − 1 neighbours. Components of size q² are cliques and give exactly the affine parts of the planes on that line other than the plane at infinity. [Run output](examples.txt) follows.

| q | Pairs checked per design | Classical | Switched |
|---:|---:|---:|---:|
| 2 | 105 | 15 | 7 |
| 3 | 780 | 40 | 22 |
| 4 | 3570 | 85 | 53 |
| 5 | 12090 | 156 | 106 |
| 7 | 79800 | 400 | 302 |
| 8 | 170820 | 585 | 457 |
| 9 | 335790 | 820 | 658 |

These finite examples illustrate the endpoints. The general upper bound is established by the Lean proof. The proof archive includes both Markdown manuscripts, the Lean file, replay configuration, transcript, example program, output and file hashes. PDFs are available separately above.
