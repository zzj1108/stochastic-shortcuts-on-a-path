# 第 253 篇 · 第三部分 | Study 253 · Part III

**射影空间参数下的超平面数最优间隙**  
**A sharp gap in hyperplane counts for the parameters of PG(n,q)**

Zijia Zhang · 2027 · AI-assisted research manuscript · 未经同行评审

[第一部分 · I](../../../papers/253.md) · [第二部分 · II](../../../papers/253-II.md) · [第三部分 · III](../../../papers/253-III.md)

[中文正文](ZH.md) · [中文 PDF](ZH.pdf) · [English text](EN.md) · [English PDF](EN.pdf)  
[Lean](HyperGap.lean) · [Infoview](verification.txt) · [复算程序](check.py) · [复算记录](checks.txt) · [ZIP](proof.zip) · [SHA-256](SHA256SUMS)

## 主要结果

记 $v_n=1+q+\cdots+q^n$。对任意整数 $q\ge 2$、$n\ge 3$，在一个 $2$-$(v_n,q+1,1)$ 设计中，超平面指大小为 $v_{n-1}$、对连线封闭的点集。设其总数为 $N$。则

$$
N=v_n\qquad\text{或}\qquad N+2q^{n-1}\le v_n.
$$

若 $q\ge 3$、$n\ge4$ 且第二端点取等，存在一个内部设计也达到低一维第二端点的超平面。从它的每个外点投影，全部内部超平面都能成为迹。正文第 6 节说明这一性质如何逐维递降。

对素数幂，结合 Jungnickel 的满值刻画与可达构造，得到非经典设计的精确最大值。这回答了 [原文第 2 节](https://opus.bibliothek.uni-augsburg.de/opus4/files/1342/mpreprint_09_036.pdf#page=11)命题 2.4 后的最大值问题。二元情形的答案已有先例，见注 2.7。本文不主张最先证明，不分类所有取等设计，也未判定 57 度摩尔图是否存在。

## The mathematical claim and the formal boundary

The new bound is a dichotomy for **all** designs with the given parameters, including designs for which no field is specified. The proof only uses incidence counts. For a prime power, combine it with Theorem 2.3 and Proposition 2.4 of D. Jungnickel, [Characterizing Geometric Designs, II](https://doi.org/10.1016/j.jcta.2010.05.004), JCTA 118 (2011), 623–633. Those published results identify the full case and give the example. Their isomorphism theory and the construction are outside the Lean file.

The public theorem `HyperGap.hyperplane_gap` accepts the point count, line size, existence and uniqueness of joins and **both directions** of the definition of a hyperplane. Its dimension is written as `n+3` for an arbitrary natural number `n`. The corollary `HyperGap.nonfull_bound` instead takes the dimension itself with `3 ≤ n`. The proof concerns a finite family of sets, so a point set is counted only once.

## 证明审查与 Lean 对照

| 步骤 | 可能的漏洞及处理 | 声明 |
|---|---|---|
| 三维起点 | 在闭子集上重新建立点的子类型，证明直线和所有平面双向对应 | `PlaneGap.Design.gap`, `Net.base` |
| 内部设计 | 通过交点与外点计数证明交集大小和延伸上界，不预设任何迹都存在 | `Net.hit`, `Net.meet`, `Net.extend`, `Net.caps` |
| 满值情形 | 由两次直线关联计数得到三点的共同超平面，无须调入射影空间分类 | `Net.allPoints`, `Net.flagCount`, `Net.three` |
| 局部损失 | 分别处理大割线、无三点共线和二元边界，三族并只用容斥下界 | `Net.secant`, `Net.tangent` |
| 投影 | 排除同时含中心与见证直线的超平面时，先进入假设存在的内部设计，再延伸交集 | `Net.saturated`, `Net.pull`, `Net.obstruct` |
| 全局 | 点度平均值保留正余项，以任意三点共属一个超平面排除全部缺陷点 | `Net.force`, `Net.gap` |
| 取等 | 明确保留 $q\ge3$ 的限制，验证对每个外点的迹满射 | `Net.descent`, `Net.extension_eq`, `Net.descent_traces` |

Except for the original three-dimensional namespace, the table abbreviates the prefix `HyperGap.`. The three-dimensional proof is included directly, without depending on a compiled sibling module.

## Verification and replay

The final 1,780-line file was loaded into [Lean Web](https://live.lean-lang.org/) under MathlibDemo, Latest Mathlib, Lean 4.38.0-rc2. The final Infoview reported zero errors, zero warnings and 12 information messages. These comprise the Lean version and 11 axiom reports. The only axioms reported were `propext`, `Classical.choice` and `Quot.sound`. The record is a transcription of the interactive run. It is not a separate local build log.

The bundled Lake configuration pins the Mathlib revision used for the Part II replay configuration. The web interface did not report its exact Mathlib commit. A local replay with this pin was not run in this session. To replay in a fresh directory with Lean's Elan, Git and Python 3.10+ available, use

```sh
lake update
lake exe cache get
lake env lean HyperGap.lean
python check.py
```

The Python program tests nine prime-field examples. It checks every point pair after the transposition, filters all original hyperplanes by line intersection, and tests trace multiplicity in two higher-dimensional ternary cases. Its candidate enumeration uses the argument in Section 7. These finite tests do not prove the all-dimensional bound. No numerical experiment is an input to the Lean proof.

The archive contains the mathematics, proof, environment files, verification record and example checks. The PDFs and archive have separate checksums. The bilingual manuscript discloses AI assistance. Independent review and a full priority search remain open.
