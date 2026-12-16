# Paper XI · 低概率下三条随机捷径的最优排列与精确渐近系数

**Optimal triples of stochastic shortcuts at low availability**  
Zijia Zhang · 14 December 2026 · Working manuscript

[中文 PDF](papers/Profile_ZH.pdf) · [English PDF](papers/Profile_EN.pdf) · [完整下载 / Project ZIP](Profile_Lean4.zip) · [Lean](ProfileMain.lean) · [构建日志 / Build log](build-log.txt) · [复算数据 / Audit](checks/audit.txt)

## 主要结论

在单位区间上放置三条双向免费捷径，每条独立地以概率 $p$ 开通，目标是使两个独立均匀随机点的期望最短距离最小。允许捷径重合。下图表示任意全局最优布局在 $p\to0^+$ 时的一阶形状，左右互为镜像。弧线高度只用来区分标签，端点偏移已放大。

![Two mirror images of the first-order optimum with exaggerated spacing](papers/wings.svg)

记最佳单条捷径的端点为 $A=(\sqrt{2}-1)/2$ 和 $B=1-A$。将三条捷径从短到长排列，必要时左右反射。左端点均为 $A+o(p)$，右端点依次为 $B-h,B,B+h$ 加上 $o(p)$，其中 $h=Vp$。

$$
V=\frac{11\sqrt{2}-12}{7},\qquad W=\frac{148-103\sqrt{2}}7.
$$

- 布局直径 $D$ 是任意两条捷径左右端点距离之和的最大值。$D/p\to 2V\approx1.016099767458$。
- 记 $B_0$ 为三条捷径都放在 $(A,B)$ 的期望成本，$M$ 为最小成本。$B_0-M=Wp^3+O(p^4)$，其中 $W\approx0.333714725082$。
- 至少一侧的三个端点的极差不超过 $4\cdot10^8p^2$。这一估计控制相对间距，允许三个点整体移动。
- 若某布局在两个概率 $0<a\le c$ 时均全局最优，则沿任意 $c\to0$ 的这类序列，$a/c\to1$。各组概率之间允许更换布局。

这些是连续模型的结论。固定正概率下是否精确共用一个端点，以及相近概率下能否失去全局最优性后再回归，本篇均未解决。

## Results and error bounds

Three labelled, bidirectional, zero-cost chords open independently with common probability $p$ on the unit interval. We minimize the expected shortest distance between two independent uniform points. Chords may coincide. [Paper X](../spread/) established the orders of magnitude. This paper determines both leading coefficients and the limiting arrangement for every optimizer.

For $0<p\le 1/1000$ set $\sigma=\sqrt{32000000p^3}$. The bounds are uniform. The constants are deliberately loose.

| Quantity | Bound |
| --- | --- |
| Endpoint diameter | $\lvert D-2Vp\rvert\le 2\sigma$ |
| Gain over three copies of the optimal single chord | $\lvert B_0-M-Wp^3\rvert\le 4000000p^4$ |
| Error per endpoint in the diagram after sorting by length and allowing reflection | $\le 5\sigma+1600000000p^2$ |
| Smaller of the left and right endpoint ranges | $\le 400000000p^2$ |
| Same optimizer at $0<a\le c\le 1/1000$ | $V(1-a/c)\le 2\sqrt{32000000c}$ |

The leading expression is minimized exactly by the illustrated trial. Its optimality for the full objective at a fixed positive probability is open here. So is true global re-entry with probability ratios approaching one. No finite-path classification is asserted.

## 证明索引 · Lean proof map

This directory is self-contained apart from Lean and Mathlib. It includes the 20 source modules of Paper X unchanged, adding 12 modules. The namespace is `LimitPath`.

| Proof step | Sources and key results |
| --- | --- |
| 双边最短路与区域 / Two-chord metric and regions | [Hubs](Hubs.lean), [Zones](Zones.lean), [Controls](Controls.lean) |
| 积分误差 / Uniform pair error | [Trim](Trim.lean), [Strips](Strips.lean), [Outer](Outer.lean) · `pair_error` |
| 主项 / Leading objective | [Coeffs](Coeffs.lean) · `reduced`, `fee_bound` and [Expansion](Expansion.lean) · `scaled_error` |
| 最小化 / Minimization | [Axis](Axis.lean) · `sort_error` and [Minimum](Minimum.lean) · `decompose`, `fan_zero`, `optimized`, `opt_errors` |
| 排列 / Ordered geometry | [Shape](Shape.lean) · `diameter_bound`, `shape` |
| 单侧聚集与极限 / Clustering and limits | [ProfileMain](ProfileMain.lean) · `endpoint_profile`, `tight_side`, `coeffs`, `profile_limits`, `same_optimizer`, `ratio_limit` |

### 复核 · Reproduction

安装 Elan 和 Python 3.11 或更新版本，解压后进入 `profile` 目录。首次运行需要下载依赖。独立复算仅使用 Python 标准库。

Install Elan and Python 3.11+ and run the following from `profile`. The pinned Lean 4.19.0 toolchain and Mathlib v4.19.0 dependencies are downloaded separately.

```sh
lake exe cache get
lake env python3 verify.py --jobs 2
```

The [verifier](verify.py) builds the dependency closure of `ProfileMain`, rejects proof placeholders and warnings, and checks all requested axiom reports. The [recorded run](build-log.txt) covers 32 modules and 77 reports, including 18 new reports. Only `propext`, `Classical.choice` and `Quot.sound` occur. Verification applies to the Lean declarations. The independent Python computations and typeset expositions are separate.

```sh
python3 checks/audit.py > reproduced.txt
diff checks/audit.txt reproduced.txt
python3 checks/figures.py
typst compile papers/zh.typ papers/Profile_ZH.pdf
typst compile papers/en.typ papers/Profile_EN.pdf
```

The [audit](checks/audit.py) truncates $\sqrt{2}$ downward at 24 decimal places and uses exact rational polygon integration on the resulting inputs. It checks two known examples, 196 pair perturbations and five trial triples at eight probabilities. These trials serve as cross-checks. The global optimum estimates follow from the proofs above. For the [Typst source](papers/main.typ) use Libertinus Serif, Noto Serif CJK SC, Noto Sans CJK SC and DejaVu Sans.

作者发起并指导项目。ChatGPT 参与问题的提出、推导、证明、形式化、复算、制图和双语写作。本文为未经同行评审的工作稿，不主张优先权。

Zijia Zhang initiated and directed the project. ChatGPT contributed to problem formulation, derivations, proofs, formalization, computations, figures and bilingual drafting. This working manuscript has not been peer reviewed and makes no priority claim.
