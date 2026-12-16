# A common interval for three stochastic shortcuts and a sharp two-shortcut bound

《三条随机捷径的公共交叠区间与双捷径精确下界》  
Zijia Zhang · Paper XVII · 16 December 2026 · Working manuscript

[中文论文](papers/Core_ZH.pdf) · [English paper](papers/Core_EN.pdf) · [Main theorems](CoreMain.lean) · [Full ZIP](Core_Lean4.zip) · [Lean log](build-log.txt) · [Exact checks](checks/audit.txt) · [Paper XVI](../split/)

![Intersection of three shortcut spans](papers/overlap.svg)

## Main results

On the unit interval, three free bidirectional chords open independently with probability $p$. Minimize expected shortest distance between two independent uniform points. Write the spans as $[a_i,b_i]$ with $L=\max_i a_i$ and $R=\min_i b_i$. A common interval concerns points between endpoints along the underlying path. A chord can only be used at its ends.

* For $0<p\le 2/5$, every globally optimal triple has $R-L>0.007$.
* For $0<p\le 1/4$, every such triple has $R-L>0.19$ and $L<0.499<0.501<R$.
* Both statements hold on the whole domain for any layout costing at most $p(1-p)^2/20000$ more than the Paper XV trial $((a,c),(a,d),(b,d))$ with $(a,b,c,d)=(0.174771,0.281289,0.681191,0.832689)$.
* With two always-open shortcuts the exact minimum is $21/25-14\sqrt{14}/75$. Set $\alpha=(9-2\sqrt{14})/5$. The pair $(\alpha/2,1/2)$ and $(1/2,1-\alpha/2)$ attains it.

All left endpoints precede all right endpoints. With the chords named by the order of their left ends, six of the fifteen sorted pairings remain. The result allows endpoint coincidences. It leaves open the optimal number of sites and global coordinates for three chords. The local theorem in Paper XVI still applies in its original box.

![Six remaining pairings of sorted endpoints](papers/orders.svg)

## 中文摘要

路径上的每条捷径由两个端点确定，其覆盖区间指两端点之间的原路径。三条捷径覆盖同一段，仍然可以不共用任何端点。

在整个单位区间上，当 $0<p\le 0.4$ 时，三条随机捷径的每个全局最优布局都必须有长度超过 $0.007$ 的公共区间。当 $0<p\le 1/4$ 时，公共长度严格超过 $0.19$，且包含 $[0.499,0.501]$。同样的结论适用于成本不超过上述参照布局加 $p(1-p)^2/20000$ 的所有布局。证明用到了两条捷径始终开通时的精确最小平均距离 $21/25-14\sqrt{14}/75$。

因此，给六个端点排序后，需要考察的配对方式由 15 种降至 6 种。重合端点依然允许。全局最优坐标和最优布局需要几个不同的点，仍待解决。

## Finite paths / 有限路径

At $p=1/4$ the following sufficient conditions apply to every optimal placement of three distinct unit shortcuts between nonadjacent vertices. Use $i/n$ for vertex $i$ among $0,\ldots,n-1$.  
三条捷径与原边长度均为 1，捷径连接不相邻顶点，三条边彼此不同。以下是充分条件，门槛尚未证明最小。

| Vertices / 顶点数 | Guarantee / 结论 |
| --- | --- |
| $n\ge 600$ | $R-L>0.004$ |
| $n\ge 1400$ | $R-L>0.10$ |
| $n\ge 55000$ | $R-L>0.19$ |
| $n\ge 335000$ | $R-L>0.19$ and $L<0.499<0.501<R$ |

## Proof guide / 证明索引

| Result / 结论 | Lean sources |
| --- | --- |
| Connected sites and separated spans / 三站与分离情形 | [Shape17](Shape17.lean) · [Separate17](Separate17.lean) |
| Pair distances and integration / 双弦距离与积分 | [Data17](Data17.lean) · [CellsX17](CellsX17.lean) · [CellsN17](CellsN17.lean) |
| Crossing and nesting formulas / 交叉与嵌套公式 | [RawX17](RawX17.lean) · [RawN17](RawN17.lean) · [PairForm17](PairForm17.lean) |
| Sharp bound and attaining example / 精确下界与取等例 | [Deterministic17](Deterministic17.lean) · [CoreMain](CoreMain.lean) |
| Three open chords / 三弦全开 | [Sort17](Sort17.lean) · [Support17](Support17.lean) · [AllOpen17](AllOpen17.lean) |
| Endpoint inequalities / 端点不等式 | [Spans17](Spans17.lean) · [Limits17](Limits17.lean) |
| Trial and comparison / 参照布局与成本比较 | [Compare17](Compare17.lean) · [Budget17](Budget17.lean) |
| Intersection and order reduction / 公共区间与次序约化 | [Interval17](Interval17.lean) · [Region17](Region17.lean) · [Orders17](Orders17.lean) |
| Finite transfer / 有限路径推论 | [Grid17](Grid17.lean) |

## Verification / 复现

Use Lean 4.19.0 with Lake, Git and Python 3.10 or newer. Mathlib is pinned. From this folder or the extracted `coregap/` directory, use an empty build directory for a clean run. Dependency downloads require network access.  
从本目录或解压后的 `coregap/` 目录运行。首次完整复现请使用新的构建目录，并联网获取依赖。

```sh
lake exe cache get
lake env python3 verify.py --jobs 4 --build-dir check
python3 -B checks/audit.py
```

The local [verification script](verify.py) follows imports from `CoreMain`. Its [log](build-log.txt) covers 185 local modules including 164 inherited modules and 21 additions. The 351 axiom reports cover 316 distinct declarations and use only `propext`, `Classical.choice` and `Quot.sound`. The verifier rejects proof placeholders, errors, warnings and nonstandard reported axioms. The combined declarations are `LimitPath.two_minimum17` and `LimitPath.global_region17`.

[Independent checks](checks/audit.py) use a [rational polygon integrator](checks/integration.py) to compare 630 two-chord cases, 135 triple checks and the trial costs. They also check the four finite transfer thresholds. Only the standard Python library is required for this audit. See [expected output](checks/audit.txt).

本地 Lean 核验覆盖 185 个模块，含新增 21 个。351 条公理报告涉及 316 个不同声明。独立的有理数积分程序核对了 630 个双弦算例、135 个三弦算例及四个有限路径门槛。对整个连续区域的证明由 Lean 完成。

The bilingual [source](papers/main.typ) uses Typst 0.15.2, Libertinus Serif, Noto Sans CJK SC, Noto Serif CJK SC and DejaVu Sans. Regenerate both diagrams and PDFs with the following commands.  
以下命令用于重新生成两幅示意图和双语论文。

```sh
python3 -B checks/figures.py
typst compile papers/en.typ papers/Core_EN.pdf
typst compile papers/zh.typ papers/Core_ZH.pdf
```

Zijia Zhang initiated and directed the project. ChatGPT contributed to problem formulation, derivations, proofs, formalization, checks, figures and bilingual writing. This manuscript has not been peer reviewed and makes no claim of priority.  
Zijia Zhang 发起并指导项目。ChatGPT 参与问题提出、推导、证明、形式化、复算、制图与双语写作。本文为未经同行评审的工作稿，不主张优先权。
