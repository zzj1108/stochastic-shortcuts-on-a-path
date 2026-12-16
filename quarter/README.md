# Global minimizers for three stochastic shortcuts at opening probability one quarter

《开通概率为四分之一时三条随机捷径的全局最优布局》  
Zijia Zhang · Paper XVIII · 16 December 2026 · Working manuscript

[中文论文](papers/Quarter_ZH.pdf) · [English paper](papers/Quarter_EN.pdf) · [Classification](Global18.lean) · [Count](QuarterMain.lean) · [Full ZIP](Quarter_Lean4.zip) · [Lean log](build-log.txt) · [Exact checks](checks/audit.txt)

![Two optimal orientations at scale](papers/orbit.svg)

## Theorem

Place three free bidirectional shortcuts on the continuous unit interval. Each opens independently with probability $1/4$. Minimize expected shortest distance between two independent uniform points. Endpoint coincidences and repeated chords are allowed in the comparison.

Up to relabelling and reflection there is exactly one minimizer. It uses four sites and has the form

$$W=((a,c),(a,d),(b,d)),\qquad 0<a<b<c<d<1,\quad b-a<d-c.$$

The two orientations are disjoint under relabelling. The [cardinality theorem](QuarterMain.lean) gives exactly **12 labelled minimizers**. Each coordinate differs from the centre below by less than $4\cdot10^{-12}$.

| Site / 站点 | Rational centre / 有理中心 |
| --- | ---: |
| $a$ | 0.174770954648 |
| $b$ | 0.281288827615 |
| $c$ | 0.681191163258 |
| $d$ | 0.832688881121 |

Write $N$ for the energy at these centres. The true minimum is in $[N-1/(4\cdot 10^{24}),N]$, where

$$N=\frac{47998431481583441913928919278961370553}{192000000000000000000000000000000000000}\approx0.24999183063324709330.$$

## 中文摘要

单位区间上三条双向捷径的通行成本为零，每条捷径以四分之一的概率独立开通。目标是最小化两个独立均匀点之间的期望最短距离。允许重合端点、重复捷径和退化捷径。

我们证明了全部全局最优布局恰好使用四个站点。忽略编号后只有图中的两个镜像布局，保留编号时共有 12 个。上表每个坐标的绝对误差小于 $4\cdot10^{-12}$。结论适用于上述连续模型。其他开通概率和有限路径上的精确最优性仍需另行论证。

## Proof map / 证明路线

1. [Paper XVII](../coregap/) places every layout of energy at most $0.2499918307$ in one of six orders at this probability, using its trial comparison. [Orient18](Orient18.lean) sorts both endpoint triples and chooses the orientation with smaller left range, allowing ties.
2. [Bridge18](Bridge18.lean) keeps exact single and pair costs on shared coordinates. In the all-open state it permits free travel between all endpoints to obtain a lower bound.
3. [Radix18](Radix18.lean), [Tags18](Tags18.lean), [Cubic18](Cubic18.lean) and [Blocks18](Blocks18.lean) prove a certificate checker for homogeneous cubics. The six certificates prove integer identities by kernel reduction. The corresponding link files prove nonnegativity and connect each identity to the geometric model.
4. [Tube18](Tube18.lean) excludes CAB and CBA from the oriented sublevel set. Every remaining order enters the box in [Paper XVI](../split/). The [local stability theorem](Sharp16.lean) forces exact endpoint coincidence at the optimum.
5. [Global18](Global18.lean) proves quantitative stability, global optimality and both directions of the classification. [QuarterMain](QuarterMain.lean) constructs a bijection with two orientations times six permutations.

![Six endpoint orders](papers/six.svg)

| Right ends | Integer witness | Geometric implication |
| --- | --- | --- |
| ABC | [CertABC18](CertABC18.lean) | [LinkABC18](LinkABC18.lean) |
| ACB | [CertACB18](CertACB18.lean) | [LinkACB18](LinkACB18.lean) |
| BAC | [CertBAC18](CertBAC18.lean) | [LinkBAC18](LinkBAC18.lean) |
| BCA | [CertBCA18](CertBCA18.lean) | [LinkBCA18](LinkBCA18.lean) |
| CAB | [CertCAB18](CertCAB18.lean) | [LinkCAB18](LinkCAB18.lean) |
| CBA | [CertCBA18](CertCBA18.lean) | [LinkCBA18](LinkCBA18.lean) |

同一个低成本布局的六个端点同时决定三种单开和三种双开成本。利用这一关联，六份整数证书将所有可能的最优布局限制到第十六篇局部定理的区域。方向按左端点跨度不大于右端点跨度选取。只有最后两种次序被排除，前四种在端点重合时可表示同一布局。

## Reproduction / 复现

From this directory, with Lean 4.19.0, Mathlib v4.19.0 and Python 3.10 or later, run the following commands. Use a fresh build directory for a full rebuild.

```sh
lake exe cache get
lake env python3 verify.py --jobs 4 --build-dir check
python3 -B checks/audit.py
```

The [verifier](verify.py) follows imports from `QuarterMain`. All 206 local modules are included, 185 inherited and 21 new. There are 366 axiom reports covering 331 distinct declarations, using only `propext`, `Classical.choice` and `Quot.sound`. The verifier rejects placeholders, nonstandard reported axioms, warnings and errors. Key results are `LimitPath.tube18`, `LimitPath.global_quarter18` and `LimitPath.twelve18`.

The [independent audit](checks/audit.py) uses only the Python standard library. It expands all 1,320 coefficients directly from the witnesses, then compares [rational polygon integrals](checks/integration.py) for 774 oriented quarter-grid layouts and 24 additional layouts. It checks the two rational trials and their relabellings and reflections. [Expected output](checks/audit.txt). The certificates require no numerical solver for verification.

核验覆盖 206 个本地模块，含新增 21 个。独立脚本逐项核验六份证书中的 1,320 个系数，通过有理数积分检查 798 个布局，并复算两组参照值。连续全局定理由 Lean 证明。正式复现不需要数值优化器。

The [bilingual source](papers/main.typ) uses Typst 0.15.2, Libertinus Serif, Noto Sans CJK SC, Noto Serif CJK SC and DejaVu Sans.

```sh
python3 -B checks/figures.py
typst compile papers/en.typ papers/Quarter_EN.pdf
typst compile papers/zh.typ papers/Quarter_ZH.pdf
```

Zijia Zhang initiated and directed the project. ChatGPT contributed to problem formulation, mathematical derivations, proofs, formalization, checks, diagrams and bilingual writing. This working manuscript has not been peer reviewed and makes no priority claim.  
Zijia Zhang 发起并指导项目。ChatGPT 参与问题提出、推导、证明、形式化、复算、制图与双语写作。本文为未经同行评审的工作稿，不主张优先权。
