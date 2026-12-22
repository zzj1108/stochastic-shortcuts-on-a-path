[整合论文目录 · Integrated papers](../README.md) · [原系列 · Series](../../README.md)

# I　两条随机捷径的首次布局转变

**The first transition for two random shortcuts**  
路径图上的临界指数与离散端点谱 · Critical exponents and discrete endpoint limits on paths

Zijia Zhang · 2026-12-22 · 12 页 / 12 pages · 研究工作稿 / Working paper

[中文 PDF](ZH.pdf) · [English PDF](EN.pdf) · [双语源稿](source.txt) · [Lean 源码与日志](lean/) · [复现包](reproduce.zip) · [校验清单](SHA256SUMS)

## 研究问题与结果

每条捷径独立地以共同概率 $p$ 开通。开通状态确定后，旅客才选择路线。在所有无序点对的期望距离总和最小的意义下，令 $p_n$ 是初始最优收益组合被追平并随后被严格超过的首个概率。

- 对充分大的 $n$，有 $c/n^2\le p_n\le C/n$。可由子列实现的幂律指数恰为 $[1,2]$。
- 对每个 $1<\alpha<2$，$n^\alpha p_n$ 的正子列极限可以任意指定。
- 在指数 2，有限极限为 $(28+20\sqrt 2)h$，其中正整数 $h$ 必须且只须使 $8h-1$ 或 $8h+1$ 可表示为 $z^2-2w^2$。前六档出现，第七档缺失。

The first transition is a crossing of affine expected-gain profiles. The proof localizes early crossings to four configurations, classifies the endpoint limits by integer norm equations and counts visits to a fixed window. Pages 7–10 contain the classification and its converse.

## 证据与边界 · Evidence and scope

| 检查 | 材料 | 覆盖范围 |
|---|---|---|
| 单位路径与首次交点 | [PathThreshold](lean/PathThreshold.lean) · [日志](lean/PathThreshold.log) | 四状态整数权重期望、最优区间及量级界 |
| 原第 1 稿核心 | [MainExamples 日志](lean/MainExamples.log) | Lean 4.19.0 重编 73 个模块、74 项公理报告 |
| 前七档 | [Levels](lean/Levels.lean) · [日志](lean/Levels.log) | 前六档的整数解和第七档的模算术排除 |
| 有限算例 | [枚举表](finite1.csv) | 4–60 点的 17,847,441 个布局。分母 0 表示没有内部首交。另核对 212、1,226、2,858 点 |

一般渐近分类与计数在正文给出书面证明。本版未完成第 1 稿全部附录和第 2、3 稿 Mathlib 工程的完整重编。整数档位的检查不能单独证明从路径到范数方程的归约。

The new Lean files address the rational-weight threshold and small integer levels. The general asymptotic arguments are given in writing. The full appendix and the original Mathlib builds for drafts 2–3 remain outside the completed replay.

解压后运行 `python3 check.py --examples` 复核算例，`python3 check.py --enumerate` 从头枚举，`python3 check.py --lean` 用 Lean 4.19.0 重编所附证明。详见包内 README。

## 原始稿件 · Source papers

[01 首次转变](../../papers/01.md) · [02 临界指数](../../papers/02.md) · [03 端点谱](../../papers/03.md)

作者发起并指导研究，ChatGPT 参与推导、形式化、计算与双语写作。未经同行评审，未认定优先权。  
Zijia Zhang initiated and directed the project. ChatGPT assisted the mathematics, formalization, computation and writing. This work has not been peer reviewed.
