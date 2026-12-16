# Paper XV · 三条随机捷径的对称性破缺与共端点上界

**Symmetry breaking and a hub bound for three stochastic shortcuts**  
Zijia Zhang · 14 December 2026 · Working manuscript

[中文全文](papers/Skew_ZH.pdf) · [English paper](papers/Skew_EN.pdf) · [Complete ZIP](Skew_Lean4.zip) · [Lean entry point](SkewMain.lean) · [Build log](build-log.txt) · [Arithmetic audit](checks/audit.txt)

![固定外侧点，同时左移两个内点。Shift both inner sites left while keeping the outer sites fixed.](papers/motion.svg)

## 两类布局的交点与全局最优性的分离

在单位区间上，三条免费的双向捷径各自以概率 $p$ 独立开通。最小化两独立均匀点之间的期望距离。连续模型允许重复和退化弦。记全部布局的最小成本为 $M$，共用一个端点的布局的最小成本为 $H$。令

$$W(a,b,c,d)=((a,c),(a,d),(b,d)),\qquad 0\le a\le b\le c\le d\le 1.$$

用 $B$ 表示满足 $c=1-b,\ d=1-a,\ 3b\le 1+a$ 的 $W$ 的最小成本。最后一个条件要求中间间距不小于两侧间距。[第十四篇](../braids/)求得 $H=B$ 在开区间内的唯一交点 $\theta$。

- **严格改进**　对每个 $0<p<1$ 都有 $M(p)<B(p)$。排除对象限于给定的对称交叉弦族及其重标号。
- **共端点上界**　设 $\rho$ 是 $0<p<1$ 中最后一个满足 $M(p)=H(p)$ 的概率。则 $5\times10^{-8}\le\rho<0.163550351077<\theta$。
- **旧交点**　取 $W(0.182757,0.260376,0.704134,0.826207)$。在 $0.18\le p\le0.222276269518$，它比两类最小成本都低超过 $p/20000$，在 $\theta$ 处的差距超过 $0.000011$。
- **范围**　$\rho$ 的精确值、所有最优布局的分类以及最优共端点概率集合是否连通仍然未知。文中的三组候选只用于证明严格比较。

## How the improvement works

With only the crossing pair open, identifying the sites gives three parallel paths between two nodes. Shortening one outer gap while lengthening the other can improve travel between the nodes. For a symmetric layout with $a<b$ put $z=1+a-3b$ and $K=z^2+8az+8a^2$. When $K>0$, shift the two inner sites left by

$$t=\min\{(b-a)/2,\ p(1-p)K/100\}.$$

The resulting cost is strictly smaller for every $0<p<1$. Separate arguments handle $a=b$ and $(a,b)=(0,1/3)$. The proof uses an upper bound on the perturbed cost and an exact expression for the symmetric cost. A different set of certificates compares fixed asymmetric layouts with the **entire** hub and restricted symmetric families.

Thus the last probability admitting a globally optimal hub is strictly below $0.163550351077$. The unique tie of the two restricted minima in Paper XIV lies strictly later. At that tie the second trial beats both minima by more than $11/10^6$. The witnesses have no asserted global optimality.

## 有限路径 · Finite paths

Use $n$ vertices, three distinct nonedges, unit costs and independent uniform ordered pairs including the diagonal. Normalize expected hops by $n$. The finite symmetric family uses $W(i,j,k,l)$ with sorted indices, $i+l=j+k=n-1$ and $j-i\le k-j$, up to relabelling.

| 开通概率 · Probability | 排除的全局最优布局 · Excluded optima | 充分顶点数 · Sufficient size |
|---|---|---|
| $1/4$ | 共端点 · Hubs | $n\ge22876$ |
| $1/4$ | 受限对称族 · Restricted symmetric family | $n\ge50000$ |
| $[0.18,0.222276269518]$ | 两族 · Both families | $n\ge402223$ |

These sizes are sufficient. Their minimality is open. Section 12 gives the extension to near-optimal plans. For example, on the displayed interval and $n\ge100$, both exclusions hold whenever $(2+9p)/n+\varepsilon\le p/20000$.

## 形式化证明 · Reproduction

Unpack the ZIP and enter `theta/`. Use Lean 4.19.0, the pinned Mathlib, Python 3.11 and SymPy. Run with assertions enabled.

```sh
lake exe cache get
lake env python3 verify.py --jobs 2
python3 -B checks/audit.py
```

The [checker](verify.py) builds the dependency graph from [SkewMain](SkewMain.lean). The recorded build covers 135 modules, including all 107 Lean modules of Paper XIV unchanged. It contains 274 axiom reports for 252 distinct declarations. The only reported axioms are `propext`, `Classical.choice` and `Quot.sound`. The checker rejects proof placeholders, custom axiom declarations and warnings.

| 证明内容 · Proof | Files |
|---|---|
| 五段积分 · Integrated network bound | [ThetaBound](ThetaBound.lean), [SkewCost](SkewCost.lean) |
| 非对称扰动 · Strict descent | [SkewDelta](SkewDelta.lean), [NoWide](NoWide.lean) |
| 精确候选与区间 · Rational trials and intervals | [Trials](Trials.lean), [Comparisons15](Comparisons15.lean), [Global15](Global15.lean) |
| 有限路径 · Rounding and exclusions | [Rounding15](Rounding15.lean), [GridShape](GridShape.lean), [GridTransfer](GridTransfer.lean), [Finite15](Finite15.lean) |

[Certificate generation](checks/certify.py) recreates 11 proof modules for comparison. The [separate integration routine](checks/integration.py) uses rational polygon clipping. The [audit](checks/audit.py) checks six trial settings, all 105 ordered grid cases with left gap shortest on the grid of sixths, and two perturbations. These sample checks supplement the proofs. [Typst source](papers/main.typ) and [diagram generator](checks/figures.py) are included.

Zijia Zhang 发起并指导项目。ChatGPT 参与问题提出、推导、证明、形式化、复算、制图和双语写作。本文为未经同行评审的研究工作稿，不主张优先权。

Zijia Zhang initiated and directed the project. ChatGPT contributed to problem formulation, derivations, proofs, formalization, computation, diagrams and bilingual writing. This working manuscript has not been peer reviewed and makes no priority claim.
