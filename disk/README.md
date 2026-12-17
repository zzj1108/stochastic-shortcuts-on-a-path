# Analytic expansion and stability of optimal hubs for three stochastic shortcuts

**三条随机捷径共端点最优布局的解析展开与稳定性**

Zijia Zhang · Stochastic Shortcuts on a Path · XXIX · 2026-12-17

[中文论文](papers/Disk_ZH.pdf) · [English paper](papers/Disk_EN.pdf) · [Lean entry point](DiskMain.lean) · [Build log](build-log.txt)

## Scope · 适用范围

单位区间上的三条独立免费捷径共用一个端点。在 $0<p\le 1/8$ 内，最优共端点布局在反射和重排意义下唯一。端点具有绝对收敛的幂级数，并有迭代、截断和能量稳定性界。去掉共端点限制后，本文借用第 13 篇的结论，只在 $0<p\le 1/20000000$ 保证全局最优。

The three shortcuts have zero traversal cost and open independently with common probability $p$. The objective averages shortest distance over the states and two independent uniform locations. The series describes an optimal hub on the stated interval. Global classification uses the earlier common-endpoint theorem on the smaller interval only. The complex radius $251/2000$ is a lower bound for the radius of convergence.

## Proof map · 证明索引

| Claim | Files and declarations |
| --- | --- |
| Polynomial map and contraction | [PolyDisk29](PolyDisk29.lean) `disk_lip29`, [Bridge29](Bridge29.lean) `bridge29` |
| Iteration and residual | [Orbit29](Orbit29.lean) `orbit_error29`, [Residual29](Residual29.lean) `posterior29` |
| Series and tails | [Holomorphic29](Holomorphic29.lean) `uniform29`, `series29`, `coeff_bound29`, [Truncate29](Truncate29.lean) `absolute29`, `truncation29` |
| Real sites and gaps | [RealBranch29](RealBranch29.lean), [Order29](Order29.lean), [GapOrder29](GapOrder29.lean) `all_gaps29` |
| Distance from optimality | [Triangle29](Triangle29.lean), [Growth29](Growth29.lean) `growth29`, [Competitor29](Competitor29.lean) `inner_loss29` |
| Exact spacing and errors | [Recovery29](Recovery29.lean) `gap_exact29`, `orbit_gap29`, `orbit_sites29` |
| Classification and stability | [Classify29](Classify29.lean) `hub_near29`, `hub_character29`, `classify29`, `best_spacing29` |
| Physical series | [DiskMain](DiskMain.lean) `series_sites29`, `sites_bound29`, `global_series29` |

## Reproduction · 复现

Run from this directory in a clean checkout with elan, Python 3 and the pinned dependencies. Choose an empty build directory for a full rebuild.

```sh
sha256sum -c SHA256SUMS
lake exe cache get
lake env python3 verify.py --jobs 4 --build-dir .proof
```

Lean 4.19.0 with Mathlib v4.19.0. The 150 inherited modules were rebuilt for this work, then 26 new modules were checked. The [record](build-log.txt) contains 357 axiom reports for 344 distinct declarations. Only `propext`, `Classical.choice` and `Quot.sound` are allowed by the checker.

The following independent calculations reproduce [the polynomial estimates](checks/audit.txt) and [six enclosures](checks/enclosures.txt). Exact rational bounds on the residual certify the numerical candidates. Decimal output and typesetting are separate from Lean.

```sh
python3 -m pip install sympy==1.14.0 mpmath==1.3.0
python3 -B checks/audit.py
python3 -B checks/enclose.py
typst compile papers/zh.typ Disk_ZH.pdf
typst compile papers/en.typ Disk_EN.pdf
```

Typeset with Typst 0.15.2, Libertinus Serif, Liberation Sans and Noto CJK SC fonts. The archive contains this directory including the manifest, excluding the archive itself.

Zijia Zhang 发起并指导研究，ChatGPT 协助推导、形式化、数值核验与双语写作。AI-assisted working manuscript. No peer review or priority claim.
