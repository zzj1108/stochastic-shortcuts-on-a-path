# Optimal spread and limits on re-entry for three stochastic shortcuts

**三条随机捷径的最优分散尺度与回归限制**  
Zijia Zhang · Paper X · 14 December 2026 · Working manuscript / 研究工作稿

[中文 PDF](papers/Spread_ZH.pdf) · [English PDF](papers/Spread_EN.pdf) · [Complete ZIP](Spread_Lean4.zip) · [Lean entry point](SpreadMain.lean) · [Build log](build-log.txt)

## How far apart should the shortcuts be? · 三条捷径应该分开多远？

Consider three independently available chords on the unit interval, each open with probability $p$. An open chord is free to traverse in either direction. We minimize expected distance between two independent uniform points. Coincident labels remain independent. The underlying model and its connection to finite paths are in [Paper IX](../continuum/).

The best single chord has length $\tau=2-\sqrt{2}$ and endpoints $\alpha=(\sqrt{2}-1)/2$ and $1-\alpha$. At low availability every globally optimal triple approaches this location. Yet no positive availability permits a completely coincident optimal triple.

![Two copies of the single optimum in green and the widened third chord in orange. The orange segments locate the pairs used in the savings estimate.](papers/tails.svg)

For a pair of labelled chords let $\delta$ be the sum of absolute left and right endpoint differences. Let $D$ be the largest pairwise distance in the triple and $R$ the sum of the three distances to the single optimum. Let $J$ be the improvement in expected cost over three copies of the single optimum. Every global minimizer at $0<p\le1$ satisfies

$$
\frac{9p}{2000(3-p)}\le D\le R,\qquad (1-p)^2 R < 24p(2-p),
$$

$$
\frac{9p^3}{2000}\le J,\qquad (1-p)^2 J\le 6p^3(2-p)^2.
$$

In particular $D$ and $R$ are of order $p$ and $J$ of order $p^3$ as $p$ tends to zero. Widening just one chord by $p/10$ gives the explicit lower bound for $J$. The comparison does not assert that this trial triple is globally optimal.

三条捷径的最优布局在低概率下向单条捷径的最优位置靠拢。最远两条之间的端点总位移与开通概率同阶，成本改善与概率的三次方同阶。这里的直径下界只保证至少两条捷径分开。稿件没有声称三条必定互异。

## Finite paths and re-entry · 有限图与回归

For $n$ vertices use distinct nonedges, unit lengths, expected **ordered** distance sum divided by $n^3$ and endpoint coordinates divided by $n$. Cancelling the empty state when comparing layouts improves the cost transfer bound for three shortcuts to $45p/n$. If $n\ge5$ and $np^2\ge20000$, any finite minimizer satisfies

$$
3p/4000\le D\le R,\qquad (1-p)^2R<48p.
$$

This sufficient condition is conservative. It is not a phase threshold.

For a common continuum minimizer at $0<a<c\le1$, necessarily $c(1-a)^2<32000a$. For a finite common minimizer under $n\ge5$ and $na^2\ge20000$, the corresponding constant is $64000$. These bounds mainly address widely separated probabilities.

If a continuum minimizer at $a,c$ loses to another layout by $d>0$ at $a<b<c$, its costs must be smaller on average with one chord open, larger with two open, and no larger with three open (strictly smaller if $c<1$). The loss obeys $d\le4b(b-a)(c-b)L$ for any matching of the two layouts with total endpoint motion $L$.

![Cost difference of two test layouts multiplied by 1000. The comparison switches twice but neither layout wins globally at the three test probabilities.](papers/example.svg)

The [independent grid example](checks/audit.txt) illustrates pairwise switches. **Whether a three-chord continuum layout can lose and regain global optimality remains open here.** No infinite family of exact finite global returns is claimed.

## Lean proof map · 证明索引

The source package includes all 11 modules of Paper IX and nine new modules. It is a standalone project. The namespace is LimitPath.

| New source | Main contents |
| --- | --- |
| [Gain](Gain.lean) | Directed savings, reflection and row integral |
| [Single](Single.lean) | Exact one-chord formula |
| [Anchor](Anchor.lean) | Quadratic cost lower bound, uniqueness and widening |
| [Tails](Tails.lean) | Integrated savings on opposite end rectangles |
| [States](States.lean) | State expansion, trial layout and strict improvement |
| [Dispersion](Dispersion.lean) | Baseline identity, diameter and radius bounds |
| [Relative](Relative.lean) | Empty-state cancellation and probability-dependent transfer |
| [ScaleLaw](ScaleLaw.lean) | Cubic improvement, finite bounds, exclusion of common optimizers |
| [SpreadMain](SpreadMain.lean) | Curvature, necessary signs and loss bound |

Install Elan and Python 3.11+ and run from this directory with the pinned dependencies.

```sh
lake exe cache get
lake env python3 verify.py --jobs 2
```

Two local Lean 4.19.0 builds gave identical verification logs for 20 modules and 59 axiom reports, including 26 new reports. The verifier checks dependencies and rejects warnings, proof holes and nonstandard axioms in the reports. The external toolchain and Mathlib binaries are not included.

### Independent audit and rendering · 独立复算与排版

```sh
python3 checks/audit.py > reproduced.txt
diff checks/audit.txt reproduced.txt
python3 checks/figures.py
typst compile papers/zh.typ papers/Spread_ZH.pdf
typst compile papers/en.typ papers/Spread_EN.pdf
```

The [audit](checks/audit.py) uses 0–1 BFS and exact triangle integration on the continuum with endpoints restricted to multiples of one eighth. It checks all 45 single chords, enumerates 16,215 unordered triples with repetitions and compares costs at three probabilities. This experiment is separate from the Lean proof. The PDF sources use Libertinus Serif, Noto Serif CJK SC, Noto Sans CJK SC and DejaVu Sans.

For background on continuous mean distance see [Garijo, Márquez and Silveira (2023)](https://doi.org/10.1007/s00025-023-01902-w).

作者发起并指导项目。ChatGPT 协助推导、证明、形式化、计算、制图及双语写作。本文为未经同行评审的工作稿，不主张优先权。

The author initiated and directed this project. ChatGPT assisted with derivations, proofs, formalization, computation, figures and bilingual drafting. This working paper has not been peer reviewed and makes no priority claim.
