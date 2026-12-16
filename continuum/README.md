# Continuum limits and re-entry of optimal shortcut layouts on paths

**路径上随机捷径的连续极限与最优布局回归**  
Zijia Zhang · Paper IX · 14 December 2026 · Working manuscript / 研究工作稿

[中文 PDF](papers/Continuum_ZH.pdf) · [English PDF](papers/Continuum_EN.pdf) · [Lean entry point](ContinuumMain.lean) · [Verification log](build-log.txt) · [Download complete ZIP](Continuum_Lean4.zip)

## What survives on long paths? · 路径变长后，回归能否保留？

[Paper VIII](../ladder/) gave a pair of three-shortcut layouts whose order switches twice. They differ by one endpoint moving one step. Their normalized cost difference is at most $p/n$, so this pair cannot by itself witness a fixed positive gap on growing paths.

第八篇中的两个布局可以两次交换名次，但归一化差距会消失。第九篇给出判断固定幅度回归的连续模型，并证明这个问题与长路径上的近似回归等价。两条捷径时排除了这种现象。三条捷径时能否出现固定幅度回归，以及是否有无穷多个阶数出现精确的有限图全局回归，仍待解决。

![At probability one half, the absolute normalized gaps for A and B of Paper VIII, multiplied by 10,000. Green represents finite paths and orange the same endpoints in the continuum.](papers/gaps.svg)

### A uniform estimate · 最优值误差

On the path with vertices $0,\ldots,n-1$, install $k$ distinct nonedges with independent availability $p\in[0,1]$. Let $F_n$ be expected total distance over **ordered** vertex pairs divided by $n^3$. This equals the previous unordered objective times $2/n^3$. The interval model $E$ uses zero-cost open shortcuts and integrates over two uniform endpoints in $[0,1]$. Limiting chords may coincide, collapse or share endpoints. Their labels remain independent.

Write $M_n$ and $M$ for the global minima. For any integer $r\ge0$ with $k\le r^2$ and $n\ge 2r+1$,

$$
-\frac{1}{n}\le M_n(p)-M(p)\le \frac{1+kp(4r+5)}{n}.
$$

For fixed $k$ this holds uniformly in $p$. The normalization of an $\varepsilon_j$-optimal layout on paths with $n_j\to\infty$, $p_j\to p$ and $\varepsilon_j\to0$ has only continuum minimizers as subsequential limits. Cluster points need not be unique.

三条捷径时可取 $r=2$。对 $n\ge 5$，上界是 $(1+39p)/n$。界对所有布局的最小值有效，常数在小规模图上可能偏大。证明中的关键步骤是将重合的连续捷径安排为不同的合法有限边。

![Three coincident interval chords at (0.4,0.6) become three distinct edges on ten vertices.](papers/grid.svg)

### Re-entry with a positive gap · 固定幅度回归

Fix $0<a<b<c\le1$ and $d>0$. These statements are equivalent.

1. One continuum layout minimizes at both $a,c$ and loses by at least $d$ to some rival at $b$.
2. Along some sequence of path orders tending to infinity, the same finite layout at each order is within $\varepsilon$ of the minimum at both $a,c$ and loses by at least $d-\varepsilon$ at $b$, with $\varepsilon\to0$. The layout can change with the order.

In the forward direction every sufficiently large order works with $\varepsilon=2(2+k(4r+5))/n$. In the reverse direction even the three probabilities may vary with convergent limits. Exact optimality at each finite order is a stronger demand. For $k=2$ the difference divided by $p$ is affine, ruling out the pattern.

## Proof map · 形式化证明索引

All declarations below are in the LimitPath namespace except the original graph lemmas in Shortcuts.

| Source | Main results |
| --- | --- |
| [Shortcuts](Shortcuts.lean), [Model](Model.lean) | Graph walks, exact graph metric, scaling, ordered sum, compact feasible set |
| [Metric](Metric.lean) | Maximal constrained pseudometric, additive defect bound |
| [Quad](Quad.lean) | Cell integration and two-variable quadrature |
| [Energy](Energy.lean) | Bernoulli mean, continuity, grid comparison |
| [Rounding](Rounding.lean) | Distinct representatives, recovery of coincident endpoints |
| [Optimum](Optimum.lean) | Existence, recovery for all probabilities, optimal_bounds, near_bound, exclusion |
| [Limits](Limits.lean) | Cost convergence, cluster points, subsequences, convergence of minima |
| [Motion](Motion.lean) | Per-label displacement bounds for finite and interval costs |
| [Return](Return.lean) | Pattern, Witness, Asymptotic, transfer, necessary, iff_limit |
| [ContinuumMain](ContinuumMain.lean) | Two-label obstruction, necessary separation, vanishing gaps |

The formal definitions take the expectation by independent binary recursion on the list of labels and integrate the recursively constructed maximal pseudometric. The graph metric is related to finite walks by theorems graph and ordered_sum. The archive includes all project sources. Lean and external dependencies are installed separately.

### Run the proof checker · 重新核验

From this directory with Python 3.11+, Elan and the pinned Lean 4.19.0 toolchain, run

```sh
lake exe cache get
lake env python3 verify.py --jobs 2
```

Mathlib is pinned to v4.19.0. The verifier uses a fresh directory by default and checks 11 modules with 33 axiom dependency reports. It rejects warnings, proof holes and nonstandard dependencies in these reports. The included [build log](build-log.txt) records a local run. Two clean builds produced identical logs. The source archive does not bundle Mathlib binaries.

### Independent check · 独立复算

```sh
python3 checks/audit.py > reproduced.txt
diff checks/audit.txt reproduced.txt
python3 checks/figures.py
typst compile papers/zh.typ papers/Continuum_ZH.pdf
typst compile papers/en.typ papers/Continuum_EN.pdf
```

The [integer audit](checks/audit.py) tests 55,485 layout–probability pairs over six choices of $(n,k)$ at $p=0,1/5,1/2,4/5,1$, plus six A/B examples. It uses 0–1 BFS and an exact triangle integration rule described on p. 10. The [output](checks/audit.txt) column minE_on_grid is the minimum over the sampled layouts only. The independent checks are outside the formal proof. Rendering uses Libertinus Serif, Noto Serif CJK SC, Noto Sans CJK SC and DejaVu Sans.

作者发起并指导本项目。ChatGPT 协助推导、证明、形式化、计算、制图及双语写作。这是未经同行评审的工作稿，不主张优先权。

The author initiated and directed the project. ChatGPT assisted with derivations, proofs, formalization, computation, figures and bilingual drafting. This working manuscript has not been peer reviewed and makes no priority claim.
