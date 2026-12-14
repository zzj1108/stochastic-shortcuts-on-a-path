# Pairwise reversals and global obstructions in an infinite family of three-shortcut paths

**路径上三条随机捷径的两次反超与全局最优性障碍**  
Zijia Zhang · Paper VIII · 14 December 2026 · Working manuscript / 研究工作稿

[中文论文](papers/Ladder_ZH.pdf) · [English manuscript](papers/Ladder_EN.pdf) · [Lean entry point](LadderMain.lean) · [Verification log](build-log.txt) · [Download the full ZIP](Ladder_Lean4.zip)

## The question · 研究问题

[Paper IV](../phase/) and [Paper VI](../global/) showed that on 18 and 26 vertices a layout can be globally optimal, lose strictly, and then be globally optimal again. Do the same proportions yield an infinite family of global examples? The obstruction below rules out this route. The existence of infinitely many path orders exhibiting global re-entry remains open.

对 $n=8k+2$、整数 $k\ge2$，原路径顶点编号为 $0,\ldots,n-1$。保留所有路径边并预设三条互异的单位捷径，每条独立地以概率 $0<p<1$ 开通。最小化所有无序点对的最短距离总和的期望。A 和 B 只相差一个端点。

$$
A=\{(k,5k),(k,7k+1),(3k,7k+1)\},\qquad
B=\{(k,5k),(k,7k+1),(3k+1,7k+1)\}.
$$

![The layout at k=3. Upper edges are shared. A uses the solid lower arc, B the dashed one.](papers/layout.svg)

| Range within this family | Proven result | 结论 |
| --- | --- | --- |
| $k\ge2$ | Exactly two pairwise crossings | 随概率增加，A 领先、B 领先、A 再领先，交点处并列 |
| $k\ge4$ | A never wins globally after a strict loss to B | 从 34 点起，A 一旦严格输给 B，便不能再全局最优 |
| $k\ge6$ | A is never globally optimal | 从 50 点起，A 在整个开区间落败 |
| $k\ge21$ | Neither A nor B is globally optimal | 从 170 点起，两者都无法取得全局最优 |

The last two cutoffs are sufficient bounds. All four rows concern orders of the form $8k+2$. The order-40 example of [Paper VII](../forty/) lies outside the progression.

## Exact comparison · 反超区间

Let $x=p/(1-p)$. Write $F$ for the quadratic **cost** obtained by removing the common empty-state contribution from expected distance and dividing by $p(1-p)^2$. Smaller is better. The two layouts satisfy

$$
2(F_A-F_B)=-10k^2-4k+(7k^2+k+2)x-2kx^2.
$$

With $b=7k^2+k+2$, the crossing odds are $x_\pm=(b\pm\sqrt{b^2-8k(10k^2+4k)})/(4k)$. B beats A exactly for $x_-<x<x_+$. Equivalently, the probability thresholds are $p_\pm=x_\pm/(1+x_\pm)$.

![Open probability intervals where B beats A, at integer k from 2 to 28.](papers/reversal.svg)

图中每条竖线只表示 B 严格胜过 A 的概率区间。两者在 $p=1/2,3/4,4k/(1+4k)$ 的胜者依次是 A、B、A。论文第 6 页给出在各概率区间击败它们的具体合法布局。

## Excluding nearby layouts · 从精确布局推广到邻域

Let $m=320t+2\le n\le321t$ with integer $t\ge100$. Match the six endpoints to those of A at $k=40t$. Allow each endpoint to move independently by up to $e$ vertices, even if a shared endpoint splits. Whenever $1100(16e+n-m)\le t$, the perturbed layout cannot be globally optimal for any $0<p<1$.

**适用于所有充分大规模的推论。** 当 $n\ge4\,000\,000\,000$，若六个端点编号除以 $n$ 后，按某个边顺序排列的每个坐标与下列向量的对应坐标相差均不超过 $1/16\,000\,000$，那么这个布局不可能全局最优。

$$
(1/8,5/8,\ 1/8,7/8,\ 3/8,7/8).
$$

These explicit constants are conservative. No sequence of globally optimal layouts with unbounded orders tending to infinity can converge to this normalized endpoint vector, even if the probability varies with the order. Other limiting shapes remain possible.

## Where to check the proofs · 形式化证明索引

The declarations use the `Ladder` namespace. The model uses integer vertex indices and finite sums with the product weights for independent availability.

| Result | Files and declarations |
| --- | --- |
| Shortest distances from graph walks, objective | [Shortcuts](Shortcuts.lean), [Model](Model.lean) · `graph`, `factor` |
| Affine cell checks, partition coverage and summation | [Lines](Lines.lean), [Sound](Sound.lean) · `run_sound`, [Check](Check.lean), [Sum](Sum.lean) · `certified` |
| Proved cubic interpolation and exact costs | [Cubic](Cubic.lean) · `evaluate`, [Charts](Charts.lean) · 50 modules, [Costs](Costs.lean) |
| Polynomial differences and sign tests | [Scale](Scale.lean), [Wide](Wide.lean), [Signs](Signs.lean) |
| Crossings and exclusions | [Crossing](Crossing.lean) · `roots`, `crossings`, [Ladder](Ladder.lean) · `pairwise`, `blocked`, `no_recovery`, `base_never`, `slide_never` |
| Perturbations and appended vertices | [Stability](Stability.lean) · `compare`, `extended`, [Transfer](Transfer.lean) · `margin`, `tube` |
| Every sufficiently large order and arbitrarily large witnesses | [LadderMain](LadderMain.lean) · `exclude_corridor`, `arbitrarily_large` |

The proof verifies affine distance formulas on 1,878 cells. Each cell sum is cubic or lower in the order parameter. Four values determine the polynomial only after the domain coverage and degree bound have been proved.

## Reproduce · 复现

Run from this directory in the repository or extracted ZIP with elan, Git and Python 3.10+. Lake uses Lean 4.19.0 and the pinned Mathlib manifest. Fetching dependencies and the Mathlib cache requires network access.

```sh
lake exe cache get
lake env python3 verify.py --jobs 3 --build-dir .proof-build
```

Use an empty directory for a clean check. Reuse the directory to resume based on source and dependency digests. Reduce to `--jobs 1` if memory is limited. The recorded build checks 67 local modules and 25 axiom reports. Reported dependencies are limited to `propext`, `Classical.choice` and `Quot.sound`. The verifier rejects warnings, placeholders and native decision procedures. Finite statements use `decide +kernel`.

从空目录可重新核验 67 个 Lean 模块及 25 项公理依赖报告。50 份分块证书内含 250 个内核判定，其中 50 个检查覆盖和分支，200 个核对插值所需的整数值。下面的独立检查不参与 Lean 证明。

### Reconstruction and independent checks · 重建与独立复算

```sh
python3 checks/reconstruct.py
g++ -O3 -std=c++17 checks/audit.cpp -o audit
./audit > reproduced.txt
diff checks/audit.txt reproduced.txt
```

The Python generator compares reconstructed charts against the checked sources. The C++ audit builds unweighted graphs and performs breadth-first searches. It checks 99 profile differences, or 297 integers, at selected orders. Its [output](checks/audit.txt) supplements the proofs for unbounded orders.

### Manuscripts · 排版

With Typst, Libertinus Serif, Noto Serif CJK SC, Noto Sans CJK SC and DejaVu Sans available, run

```sh
python3 checks/figures.py
typst compile papers/zh.typ papers/Ladder_ZH.pdf
typst compile papers/en.typ papers/Ladder_EN.pdf
```

The author initiated and directed the project. ChatGPT assisted with derivations, proofs, formalization, computation, figures and bilingual drafting. This working manuscript has not been peer reviewed and makes no priority claim.

作者发起并指导本项目。ChatGPT 协助数学推导、证明、形式化、计算、制图和双语写作。本文尚未经过同行评审，不主张优先权。
