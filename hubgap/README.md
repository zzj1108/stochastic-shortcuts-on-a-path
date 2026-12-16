# Paper XIII · 三条随机捷径的共端点结构何时失效？

**When do three stochastic shortcuts lose their common endpoint?**  
Zijia Zhang · 14 December 2026 · Working manuscript

[中文论文](papers/Hub_ZH.pdf) · [English manuscript](papers/Hub_EN.pdf) · [Complete ZIP](Hub_Lean4.zip) · [Lean](HubMain.lean) · [Build log](build-log.txt) · [Exact audit](checks/audit.txt)

![从左到右依次为外侧和内侧共端点布局、四点比较布局。Outer hub, inner hub and four-site competitor.](papers/layouts.svg)

## 研究结论

单位区间上有三条双向免费捷径，每条以相同概率 $p$ 独立开通。起点和终点独立均匀，目标为期望最短距离。共端点允许三条弦朝向不同，也包括重复和退化情形。

- $0<p\le 5\times10^{-8}$ 时，最优解共用外侧端点，除反射和重标号外唯一。[第十二篇](../joint/) 的充分上界为 $10^{-16}$。
- $19/50\le p<1$ 时，四点布局严格优于所有共端点布局。即便公共点位于中间或边界，结论也成立。
- 在 $(0,1]$ 上，任何一套固定的共端点布局至多在一个概率处全局最优。
- 在 $p<1$ 的范围内，存在最后一个允许共端点最优解的概率，位于 $[5\times10^{-8},0.38)$。尚未证明所有更小的正概率都允许共端点解。
- 有限路径的捷径通行计一步。$p=1/2$ 时，顶点数 $n\ge14200$ 足以排除三条捷径共用一个顶点的全局最优解。此界没有最小性主张。

## Findings

Three labelled, zero-cost, bidirectional chords on the unit interval open independently with common probability $p$. We minimize the expected distance of independent uniform points. A hub is incident to all three chords, including mixed orientations, repeated edges and loops.

For $0<p\le 5\times10^{-8}$ the optimal orbit under reflection and relabelling is unique and has an outer hub. Every fixed hub layout can minimize at most once on $(0,1]$. Below one there is a last probability admitting a hub optimum, which belongs to $[5\times10^{-8},0.38)$. Its exact location and connectedness of the set of such probabilities remain open here.

For $19/50\le p<1$ use four equally spaced sites $a,b,c,d$ with $d=1-a$. Connect $ac,ad,bd$. Use $a=3/20$ below $0.70$ and $a=(7-\sqrt{34})/10$ thereafter. Every hub costs strictly more than the competitor by a margin exceeding $p(1-p)(p-3/8)/400$. The switch at $0.70$ is a proof choice. The competitor's global optimality is undetermined.

On an $n$-vertex path the three distinct shortcut edges join nonadjacent vertices and cost one hop each. At $p=1/2$ a common vertex is impossible for an optimal triple when $n\ge14200$. See Section 12 for a general bound allowing near optimizers.

## 证明索引 · Proof map

| Question | Lean declarations in LimitPath |
| --- | --- |
| Two hub types and the competitor | [hub_cases](HubCases.lean), [cross_area](CrossArea.lean), [braid_bound](TreeCost.lean) |
| Uniform exclusion | [interpolateGap](Margin.lean), [certOne](Tangent.lean), [defeats_hubs](Exclusion.lean) |
| Mixed hubs and boundary cases | [mixed_early](InnerLoss.lean), [variation_hub](VariationHub.lean), [strict_sites](StrictSites.lean) |
| No return for fixed hubs | [recover_outer](RecoveryHub.lean), [hub_structure and hub_strict_loss](HubMain.lean) |
| Stability and uniqueness | [adapt](Adaptive.lean), [stable](Forced.lean), [orbit_low](LowOrbit.lean) |
| Last hub and finite paths | [last_hub](LastHub.lean), [finite_gap and finite_half](FiniteGap.lean) |

## 核验与复算 · Reproduction

Use Lean 4.19.0 with the pinned Mathlib manifest. From this directory, run

```sh
lake exe cache get
lake env python3 verify.py --jobs 2
```

The [verifier](verify.py) builds all 76 modules reachable from HubMain, including 50 inherited modules and 26 added here. Its 149 axiom reports cover 145 distinct declarations. Only `propext`, `Classical.choice` and `Quot.sound` occur. The build rejects warnings and proof placeholders. The text and programs are separate from the formal statements.

The [audit](checks/audit.py) uses Python 3.10+ and SymPy. It reconstructs ten rational polynomial certificates, checks their square terms against Lean, and calls a separate [polygon integrator](checks/integration.py). It verifies the exact half-probability example by open-state enumeration. The diagram and Typst sources use Libertinus Serif, Noto Serif CJK SC, Noto Sans CJK SC and DejaVu Sans.

```sh
python3 -B checks/audit.py > reproduced.txt
diff checks/audit.txt reproduced.txt
python3 checks/figures.py
typst compile papers/zh.typ papers/Hub_ZH.pdf
typst compile papers/en.typ papers/Hub_EN.pdf
```

Zijia Zhang 发起并指导项目。ChatGPT 参与问题提出、推导、证明、形式化、复算、制图和双语写作。本文是未经同行评审的研究工作稿，不主张优先权。

Zijia Zhang initiated and directed the project. ChatGPT contributed to problem formulation, derivations, proofs, formalization, computation, diagrams and bilingual writing. This working manuscript has not been peer reviewed and makes no priority claim.
