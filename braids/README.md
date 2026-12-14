# Paper XIV · 三条随机捷径的单次交叉与最优四点间距

**A single switch between hub and crossing layouts for three stochastic shortcuts**  
Zijia Zhang · 14 December 2026 · Working manuscript

[中文全文](papers/Braid_ZH.pdf) · [English paper](papers/Braid_EN.pdf) · [Complete ZIP](Braid_Lean4.zip) · [Lean entry point](BraidMain.lean) · [Build log](build-log.txt) · [Arithmetic audit](checks/audit.txt)

![Two comparison layouts drawn to scale. The ring marks the hub. 左图为共端点，右图为对称交叉弦。](papers/layouts.svg)

## 结论

在单位区间上放置三条免费双向捷径，各自以概率 $p$ 独立开通。以两独立均匀点间的期望最短距离为成本，允许带标号的弦重合或退化。下列两个函数均指**一族布局的最小成本**，图中给出用于证明的候选布局。

- $H(p)$ 包括所有共端点布局，公共点可以位于中间。
- $B(p)$ 对应 $(a,c),(a,d),(b,d)$，其中 $c=1-b$，$d=1-a$，$0\le a\le b$ 且 $3b\le1+a$。最后一个条件表示中间间距至少等于两侧间距。

在 $0<p<1$ 中，$H(p)=B(p)$ 有且仅有一个解 $\theta$，满足

$$0.222276269517<\theta<0.222276269518.$$

| 概率范围 | 可严格推出的结论 |
| --- | --- |
| $0<p<\theta$ | $H(p)<B(p)$，这一交叉弦族中没有全局最优解 |
| $p=\theta$ | 两族打平。如果此时共端点全局最优，则也有不同的四点交叉弦全局最优解 |
| $\theta<p<1$ | $B(p)<H(p)$，任何共端点布局都无法全局最优 |
| $0<p\le 1/5$ | $B(p)-H(p)>0.0003p^3$ |
| $0<p\le 1/2$ | 交叉弦族内最优参数唯一，且 $0<a<b$、$3b<1+a$，因此等间距布局严格次优 |

设 $\rho$ 是 $(0,1)$ 内允许共端点全局最优的最后一个概率。结合[第十三篇](../hubgap/) 得到 $5\times10^{-8}\le\rho\le\theta$。**是否有 $\rho=\theta$ 仍然未知**，不对称、五点或六点等布局可能更早胜出。

有限路径上，三条捷径是互异的非邻接点对，开通后通行计一步。$p=1/4$ 且 $n\ge176250$ 时，任何全局最优布局都不共用一个顶点。这是充分条件，未证明最小性。

## Results and scope

Each of three zero-cost bidirectional chords opens independently with probability $p$. We minimize expected distance between two independent uniform points on the unit interval. Repeated chords and loops are allowed. The hub family includes both outer and inner hubs. The crossing family consists of the symmetric four-site layouts specified above, including their boundary.

The two family minima cross once on $(0,1)$, strictly inside the displayed interval of width $10^{-12}$. Hubs win to the left and crossing layouts to the right. The last globally optimal hub parameter is bounded above by $\theta$. Whether another family wins earlier remains open. When $0<p\le 1/2$ the optimal crossing parameters are unique and the middle gap is strictly larger than the equal outer gaps.

For two open crossing chords the excess in the uncorrected cap integral is $(1+a-3b)^3/12$ over both directions. This yields a cubic cost in the sites. Rational polynomial certificates, followed by a secant comparison, control the two lower envelopes without differentiating the minimizers.

At $p=1/4$ the trial $(a,b)=(0.169827,0.302852)$ beats every continuous hub by more than $1/15000$. On a finite path with $n\ge5$ vertices, three distinct nonedges and unit costs, an $\varepsilon$-optimal plan cannot have a hub if $47/(4n)+\varepsilon\le1/15000$. Here $\varepsilon$ is measured in expected hops divided by $n$. For exact optima, $n\ge176250$ suffices.

## 证明索引 · Proof map

Lean declarations are in namespace `LimitPath`. The index gives file and declaration separately.

| Topic | File | Declaration |
| --- | --- | --- |
| Two open crossing chords | [CrossMetric](CrossMetric.lean), [Corrected](Corrected.lean) | `cross_eq_min`, `cross_point_eq` |
| Folded integral | [FoldIntegral](FoldIntegral.lean), [WideArea](WideArea.lean) | `ribbon_area`, `area_exact` |
| Exact normalized cost | [WideFormula](WideFormula.lean) | `formula` |
| Cubic separation near zero | [Support](Support.lean), [Start](Start.lean) | `support`, `small_rate` |
| Interval comparisons | [Intervals](Intervals.lean) | `early_end`, `exclude_upper` |
| No reverse crossing | [Fence](Fence.lean), [Switch](Switch.lean) | `no_reverse`, `exists_tie` |
| Global consequence | [Threshold](Threshold.lean) | `single_switch`, `unique_tie`, `last_bound` |
| Uniqueness and internal sites | [ConvexB](ConvexB.lean), [InteriorB](InteriorB.lean) | `midpoint_ineq`, `unique_braid`, `strict_braid`, `unequal` |
| Quarter probability | [Quarter](Quarter.lean) | `quarter_gap`, `finite_quarter`, `finite_quarter_exact` |
| Conditional coexistence | [BraidMain](BraidMain.lean) | `coexistence`, `before_switch` |

## 核验与复算 · Reproduction

Use Lean 4.19.0, the pinned Mathlib release and Python 3.11+ from this directory. The archive contains the local proof sources, both papers and verification scripts. Lean and external packages are installed separately.

```sh
lake exe cache get
lake env python3 verify.py --jobs 2
```

The [verifier](verify.py) checks all 107 modules reachable from `BraidMain`, including 76 unchanged modules from XIII and 31 additions. The 206 axiom reports cover 194 distinct declarations. The only reported axioms are `propext`, `Classical.choice` and `Quot.sound`. Warnings, proof placeholders and nonstandard reported axioms fail the build. The check concerns the Lean statements and their proofs. The prose, illustrations and Python scripts receive separate checks.

The optional audit needs SymPy. It regenerates the rational certificates in memory, compares the generated Lean modules with disk and integrates sample layouts independently by [polygon clipping](checks/integration.py). No numerical optimizer is required. The arithmetic uses exact fractions. Decimal columns in the audit are for display. The PDFs use Typst, Libertinus Serif, Noto Serif CJK SC, Noto Sans CJK SC and DejaVu Sans.

```sh
python3 -B checks/audit.py > reproduced.txt
diff checks/audit.txt reproduced.txt
python3 checks/figures.py
typst compile papers/zh.typ papers/Braid_ZH.pdf
typst compile papers/en.typ papers/Braid_EN.pdf
```

Zijia Zhang 发起并指导项目。ChatGPT 参与问题提出、推导、证明、形式化、复算、制图和双语写作。本文是未经同行评审的研究工作稿，不主张优先权。

Zijia Zhang initiated and directed the project. ChatGPT contributed to problem formulation, derivations, proofs, formalization, computation, diagrams and bilingual writing. This working manuscript has not been peer reviewed and makes no priority claim.
