# The exact asymptotic cost of limiting endpoint separation for three stochastic shortcuts

[中文论文](papers/Frontier_ZH.pdf) · [English manuscript](papers/Frontier_EN.pdf) · [Series card](../papers/24.md) · [Lean package](Frontier_Lean4.zip)

**Zijia Zhang · Paper XXIV · 17 December 2026**

Choose three independent shortcuts on the unit interval, each usable at zero cost with probability $p$. Of the six endpoints pick four, sort them and take their smallest adjacent gap. Let $\rho$ be the largest such gap over the choices. Let $M(p,r)$ be the minimum expected mean distance under $\rho\le r$, and $m(p)$ the unrestricted minimum. For every $s\ge0$ and $0<p\le10^{-3}$ we prove

$$
\left|\frac{M(p,sp)-m(p)}{p^3}-\frac{W}{4}\max(0,1-s/V)^2\right|\le 8\cdot10^6 p,
\quad V=\frac{11\sqrt2-12}{7},\quad W=\frac{148-103\sqrt2}{7}.
$$

令 $\rho$ 表示从六个端点中取四个所能达到的最大最小间距。把它限制在 $sp$ 以内时，代价的三次项满足上面的统一公式。特别地，至多使用三个位置的首项损失为 $Wp^3/4$，占无约束分散收益首项的四分之一。对固定的近优容差系数，严格位于临界曲线两侧时可判定是否必有四点分离。等号情形尚须更高阶分析。

## Verification / 复现

Use Lean and Mathlib v4.19.0, Python 3.11+ and SymPy 1.14 for the independent calculation. From this directory run

```sh
sha256sum -c SHA256SUMS
lake exe cache get
lake env python3 verify.py --jobs 4 --build-dir .proof
python3 checks/audit.py
```

The 59-module dependency closure includes 52 earlier modules. The seven additions are `Cover24`, `Axis24`, `Fee24`, `Cap24`, `Trial24`, `FrontierMain` and `Threshold24`. Start with [frontier_bound24 and three_limit24](FrontierMain.lean) and [transition24 and counter24](Threshold24.lean). The [build log](build-log.txt) records 131 axiom reports. The [audit](checks/audit.txt) recomputes trial coefficients directly from eight opening states. The global lower bound is proved in Lean. Typeset the two editions with Typst 0.15.2 from `papers/en.typ` and `papers/zh.typ`.

Zijia Zhang initiated and directed this research. ChatGPT assisted with derivations, formalization, computation, graphics and writing. Working manuscript without peer review or a priority claim. 本文为研究工作稿，未经同行评审。
