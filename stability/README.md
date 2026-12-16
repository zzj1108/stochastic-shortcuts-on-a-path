# Paper XIX · Global stability and monotone motion of optimal sites for three stochastic shortcuts

**三条随机捷径的全局稳定区间与最优站点的单调移动**  
Zijia Zhang · 16 December 2026 · Bilingual working manuscript

[中文论文](papers/Stability_ZH.pdf) · [English manuscript](papers/Stability_EN.pdf) · [Lean and sources ZIP](Stability_Lean4.zip) · [Main proof](MotionMain.lean) · [Certified coordinates](StabilityMain.lean) · [Lean log](build-log.txt) · [Rational audit](checks/audit.txt)

## 主要结论

在单位区间上设置三条双向捷径，每条独立地以相同概率 $p$ 开通，开通时通行成本为零。两个旅客位置独立均匀分布，目标是最小化两点间的期望最短距离。允许端点重合、捷径重复和退化。

对每个实数 $0.24\le p\le 0.26$，全局最优布局恰好使用四个站点 $a<b<c<d$。选取 $b-a<d-c$ 的方向，三条捷径为 $(a,c),(a,d),(b,d)$。标准坐标唯一。计入反射和编号后恰有 12 个最优布局。

概率增加时，$a,c$ 严格左移，$b,d$ 严格右移。两侧间隔扩大，三条捷径共同跨越的区间缩短。区间内任意两个不同概率都没有共同的最优布局。下图用五组经核验的坐标展示趋势，折线仅辅助阅读。

![Changes from p = 0.25 in thousandths of path length](papers/motion.svg)

## Result

Each zero-length, bidirectional shortcut on the unit path opens independently with the same probability. We minimize mean distance between independent uniform points. For every real $p$ in $[0.24,0.26]$, all minimizers are obtained from a unique canonical triple $((a,c),(a,d),(b,d))$ by relabelling and reflection. The orientation satisfies $0<a<b<c<d<1$ and $b-a<d-c$. Each orientation has six labellings.

For **any** two parameters $p<r$ in this interval, set $h=r-p$ and $\Delta x=x(r)-x(p)$. The following bounds hold simultaneously.

| Signed displacement per unit probability | Lower | Upper |
|---|---:|---:|
| $-\Delta a/h$ | 0.060 | 0.200 |
| $\Delta b/h$ | 0.230 | 0.470 |
| $-\Delta c/h$ | 0.220 | 0.490 |
| $\Delta d/h$ | 0.035 | 0.165 |

The figure uses $1000(x(p)-x(0.25))$. Page 11 gives all twenty rational centres at five probabilities with coordinate errors at most $10^{-15}$. The proof of motion uses exact secant identities at arbitrary parameters.

## 证明结构与复核 · Proof and checks

1. [Paper XVIII](../quarter/) provides a verifier for cubic inequalities. [Blend19](Blend19.lean) handles the probability dependence. Thirty certificates cover six endpoint orders and five controls. [Localize19](Localize19.lean) restricts every global optimizer.
2. [Merge19](Merge19.lean) and [Rigid19](Rigid19.lean) establish merger of split sites and uniqueness. [Band19](Band19.lean) classifies the orbit.
3. [Grad19](Grad19.lean) and the four row proofs yield [motion19, no_repeat19 and stable_interval19](MotionMain.lean). [Pin19](Pin19.lean) converts residuals into error bounds for [table19](StabilityMain.lean).

Lean 4.19.0 and Mathlib v4.19.0. The archived verification covers 280 modules, including 74 new ones and 206 unchanged from XVIII. The run reused previously checked modules with matching input hashes. The 412 axiom reports cover 375 distinct declarations. The only listed axioms are `propext`, `Classical.choice` and `Quot.sound`. No proof placeholders or native decision procedure are used.

本次核验覆盖 280 个模块，其中新增 74 个，另外 206 个沿用上一版已核验且输入哈希一致的模块。独立脚本逐项展开 6,600 个多项式系数，检查 798 个端点排列样例、六次参照布局比较和五组驻点残差。全区间结论由 Lean 对实数的证明给出。

## Reproduce · 复现

Install elan and Python 3. From the extracted directory containing `lean-toolchain`, run the commands below. The first run needs network access for dependencies. Use a fresh build directory for a clean verification. The standalone [audit](checks/audit.py) uses Python's standard library and [exact polygon integration](checks/integration.py).

```sh
lake exe cache get
lake env python3 verify.py --jobs 4 --build-dir check
python3 -B checks/audit.py
```

The ZIP includes all Lean modules, verification logs, audit scripts, figures and manuscript sources. The compiled PDFs are available separately above.

压缩包含全部 Lean 模块、核验日志、复核脚本、插图和论文源文件。两份 PDF 可从本页顶部单独下载。

Optional figure and PDF build with Typst, Libertinus Serif, Noto Sans/Serif CJK SC and DejaVu Sans installed.

```sh
python3 -B checks/figures.py
typst compile papers/en.typ papers/Stability_EN.pdf
typst compile papers/zh.typ papers/Stability_ZH.pdf
```

## Scope · 结论范围

The interval is sufficient. Its endpoints have not been proved to be transitions. The result concerns the continuous zero-cost model. A finite path with unit-cost shortcuts requires additional analysis.

本文证明了一个稳定区间，最大范围和相变点仍待研究。结论只涉及连续路径的免费捷径模型。本稿未经同行评审，不主张优先权。Zijia Zhang 发起并指导项目，ChatGPT 参与问题提出、推导、证明、形式化、复核、制图和双语写作。

Zijia Zhang initiated and directed the project. ChatGPT contributed to formulation, derivations, proofs, formalization, checks, graphics and bilingual writing. Working manuscript, without peer review or a priority claim.
