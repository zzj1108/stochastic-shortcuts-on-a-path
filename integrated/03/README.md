[整合论文目录 · Integrated papers](../README.md) · [原系列 · Series](../../README.md)

# III　连续极限与低概率下的最优三捷径

**Continuum limits and optimal triples at low availability**  
Zijia Zhang · 2026-12-22 · 17 页 / 17 pages · 研究工作稿 / Working paper

[中文 PDF](ZH.pdf) · [English PDF](EN.pdf) · [双语源稿](source.txt) · [Lean 源码与日志](lean/) · [计算日志](records/) · [复现包](reproduce.zip) · [校验清单](SHA256SUMS)

## 主要结果

路径上预先布置独立开通的捷径，观察状态后选择路线。有限路径上每条开通边长为一，连续模型在单位区间上允许重合且开通捷径免费。

- 第 3–5 页证明最优值的一致误差界，给出连续回归与有限图近似回归的等价条件，并用同一个可行对手说明两两交叉不足以判定全局回归。
- 第 6–12 页证明三条捷径重复放在最优单边位置总能被改进。当 $0<p\le10^{-10}$ 时，连续最优三元组精确共用一个端点。这是本证明的充分范围，未确定临界概率。
- 第 13–15 页证明除反射和重编号外的唯一性。该布局在其他正概率下严格失优。另一侧三端一阶等距，二阶修正使右间距在充分小的正概率下更短。
- 第 16 页把中点误差与局部强凸性结合起来。若 $p\to0^+$ 且 $np^2\to\infty$，按中点缩放的有限最优端点与连续解相差 $O(n^{-1/2})$。若 $np^4\to\infty$，二阶修正也保留。该结论没有要求有限图上必须精确共用顶点。

The interval optimizer has an exact common endpoint for $0<p\le10^{-10}$ and is unique up to symmetry. A displacement-sensitive comparison proves exact sharing. The polynomial cost on the shared side yields the second-order gap asymmetry. A midpoint estimate transfers the coordinates to growing finite paths under a joint limit. Global re-entry of continuum triples outside the proved range is left open in this paper.

## 核验范围 · Verification scope

| 文件 | 本轮实际核对 |
|---|---|
| [Rounding.lean](lean/Rounding.lean) · [日志](lean/Rounding.log) | 三个标签的合法互异取整，有理单坐标的中点误差 |
| [Sharing.lean](lean/Sharing.lean) · [日志](lean/Sharing.log) | 在距离假设下推出一侧直径界，核对整数缩放后的严格比较余量 |
| [SecondOrder.lean](lean/SecondOrder.lean) · [日志](lean/SecondOrder.log) | 四个驻点方程到二次项的代回，间距差系数和符号所需的整数不等式 |
| [有理数积分](records/integrate.log) | 4,818 个相邻端点恒等式，4–8 点图上 2,364 个不同开通边集的中点界，以及第 5 页反例 |
| [符号求解](records/stationary.log) | 从共端点成本函数重新求导，解出两阶向量、间距差与三阶收益系数 |

本次新增的三个 Lean 文件用 4.19.0 和 Std 重编。九条公理报告均无自定义公理。原 9–12 稿的 Mathlib 工程尚未完成全量重编。本文完整的积分、误差估计、全局最优性、解析展开与跨模型极限依靠书面证明。

The Lean supplement covers selected lemmas and algebraic certificates. The chain from shortest-path integrals to global minimizers and the joint limit is a written proof. The finite runs test the implementations. The original Mathlib projects have not been fully replayed here.

解压复现包后运行 `python3 check.py --lean --examples`。重建两种语言的 PDF 可加 `--pdf`。依赖版本与命令说明见包内 README。

## 原始稿件 · Source manuscripts

[09 连续极限](../../papers/09.md) · [10 分散尺度](../../papers/10.md) · [11 一阶排列](../../papers/11.md) · [12 精确共端点](../../papers/12.md)

作者发起并指导研究，ChatGPT 参与推导、形式化、计算和双语写作。未经同行评审，未认定优先权。  
Zijia Zhang initiated and directed the research. ChatGPT assisted the mathematics, formalization, computation and writing. This work has not been peer reviewed.
