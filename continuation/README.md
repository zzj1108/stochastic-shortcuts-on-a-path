# The optimal hub branch and a corner at a two-family switch for three stochastic shortcuts

**三条随机捷径的共端点最优分支与两类布局切换处的折点**

Zijia Zhang · Stochastic Shortcuts on a Path · XXX · 2026-12-17

[中文论文](papers/Continuation_ZH.pdf) · [English paper](papers/Continuation_EN.pdf) · [Lean](ContinuationMain.lean) · [Build log](build-log.txt)

## Results · 主要结论

The three shortcuts on the unit interval are free when open, with independent common opening probability $p$. In the hub family all three share a site. For $0<p\le 1/4$, its minimizing layout is unique up to reflection and relabelling. The four ordered sites form a bi-Lipschitz function of $p$. A polynomial iteration has uniform error at most $(3/4)^n/10$.

The second family uses $(c,1-d),(c,1-c),(d,1-c)$ with $0\le c\le d$ and $3d\le 1+c$. Paper XIV locates their single switch. The minimum on the union is nondifferentiable there. The derivative gap exceeds $7/10000$ for the two layouts frozen at the switch.

在共端点族与指定对称交叉族的交点，若共端点布局全局最优，则两族同时全局最优，全局最优值不可导。否则，某个固定布局在交点的整个邻域内严格胜过两族。第 XV 篇已单独证明后一种情形发生，非对称布局在交点的优势超过 0.000011。Paper XV settles this alternative via a separately verified asymmetric witness.第 XIII 篇提供的无条件全局区间仍为 $0<p\le1/20000000$。

## Lean proof map · 形式化索引

| Result | Proof |
| --- | --- |
| Interior stationary point | [Existence30](Existence30.lean) · [Select30](Select30.lean) |
| Quadratic growth and inner exclusion | [Triangle30](Triangle30.lean) · [Growth30](Growth30.lean) · [Competitor30](Competitor30.lean) |
| Optimal orbit, spacing and continuation | [Classify30](Classify30.lean) · [GapOrder30](GapOrder30.lean) |
| Weighted contraction, invariant box | [Secant30](Secant30.lean) · [Invariant30](Invariant30.lean) |
| Iteration and residual certificates | [Iterate30](Iterate30.lean) · [Polynomial30](Polynomial30.lean) |
| Two-sided parameter control | [Motion30](Motion30.lean) · [Inverse30](Inverse30.lean) |
| Winners and derivative obstruction | [Contest30](Contest30.lean) · [Prices30](Prices30.lean) · [Corner30](Corner30.lean) |
| Global alternative, separation | [Alternative30](Alternative30.lean) · [Separation30](Separation30.lean) |
| Ten-place rounding on the switch window | [Window30](Window30.lean) · `decimals30` |
| Main theorems | [ContinuationMain](ContinuationMain.lean) |

## Reproduce · 复现

Run from this directory with elan and Python 3. Start with an empty build directory.

```sh
sha256sum -c SHA256SUMS
lake exe cache get
lake env python3 verify.py --jobs 4 --build-dir .proof
python3 -B checks/audit.py
```

Lean 4.19.0 and Mathlib v4.19.0. All 176 inherited modules were rebuilt, then 27 additional modules were checked. The final log has 421 axiom reports covering 406 distinct declarations. The verification script permits only `propext`, `Classical.choice` and `Quot.sound`.

The independent [Python calculation](checks/audit.py) uses the standard library. Decimal iteration proposes candidates. Rational residuals and Bernstein coefficients certify the enclosures in [audit.txt](checks/audit.txt). Lean checks the general bounds and the five ten-place switch values directly. The other numerical examples are separate checks.

Typeset with Typst 0.15.2, Libertinus Serif, Liberation Sans and Noto CJK SC fonts.

```sh
typst compile papers/zh.typ Continuation_ZH.pdf
typst compile papers/en.typ Continuation_EN.pdf
```

The archive includes the manifest and its listed files. Zijia Zhang initiated and directed this project. ChatGPT contributed to derivations, formalization, computations and bilingual writing. Working manuscript without peer review or priority claim.
