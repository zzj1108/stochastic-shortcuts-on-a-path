[整合论文目录 · Integrated papers](../README.md) · [原系列 · Series](../../README.md)

# II　三条随机捷径的全局回归

**Global re-entry with three random shortcuts**  
有限相图、切换上界与放大后的永久失优 · Phase diagrams, switch bounds and loss of optimality under scaling

Zijia Zhang · 2026-12-22 · 14 页 / 14 pages · 研究工作稿 / Working paper

[中文 PDF](ZH.pdf) · [English PDF](EN.pdf) · [双语源稿](source.txt) · [Lean 源码与日志](lean/) · [复现包](reproduce.zip) · [校验清单](SHA256SUMS)

## 研究问题与结果

一组最优捷径在开通概率提高时被超过，以后还能重新成为全局最优吗？对三条独立同概率开通的单位捷径，最小的此类路径有 **18 个顶点**。允许首尾并列，中间必须严格落败。相同收益组合的布局始终并列。

| 顶点数 | 合法布局 | 最优开区间 | 开区间优胜组合 | 回归组合 |
|---:|---:|---:|---:|---:|
| 18 | 410,040 | 8 | 7 | 1 |
| 26 | 4,455,100 | 14 | 13 | 1 |
| 40 | 67,537,210 | 21 | 20 | 1 |

第 5 页给出回归的精确区间，第 12–13 页列出完整相图。第 6–7 页利用路径上距离为二的点对计数，收紧已知两端最优时的失利检测界。第 9–11 页证明两种自然放大方法的局限。是否存在无穷多个发生回归的规模仍未解决。

The smallest order exhibiting global re-entry is 18. We give complete phase tables for orders 18, 26 and 40 and prove two obstructions to scaling these examples. Pairwise crossings alone cannot certify global optimality.

## 证据与边界 · Evidence and scope

- [Graph.lean](lean/Graph.lean) 与 [日志](lean/Graph.log) 从六套具体布局的端点计算七个非空状态，证明最短路及对应收益组合。定理 reentry18、reentry26、reentry40 显式保留覆盖假设 bound。
- [Reentry.lean](lean/Reentry.lean) 与 [日志](lean/Reentry.log) 在三张非支配表上检查指定赔率处的最优、失利和回归。
- [Mesh.lean](lean/Mesh.lean) 与 [日志](lean/Mesh.log) 检查采样界所用的整数推论与取等排除。
- [全区间记录](phase-report.json) 来自 4–18、26、40 点共 73,166,738 个布局的独立枚举。另用广度优先搜索检查 419 个非支配代表。表中赔率四元组 $(a,b,c,s)$ 表示 $(-b+s\sqrt{b^2-4ac})/(2a)$。

本轮用独立枚举支持覆盖假设。全局覆盖、完整相图与最小性尚未在这组新 Lean 文件中从图定义全部推出。原第 4–8 稿 Mathlib 工程未完成全量重编。

The graph-level re-entry proofs are conditional on coverage by the listed profiles. Exhaustive enumeration supplies that evidence. The new Lean supplement does not derive all-layout coverage, the entire phase diagram or minimality from graph definitions. The original Mathlib builds for drafts 4–8 remain outside this replay.

解压后运行 `python3 check.py --examples` 复核算例，`python3 check.py --enumerate` 从头枚举，`python3 check.py --lean` 用 Lean 4.19.0 重编所附证明。详见包内 README。

## 原始稿件 · Source papers

[04 最小规模](../../papers/04.md) · [05 切换界](../../papers/05.md) · [06 采样](../../papers/06.md) · [07 赔率比](../../papers/07.md) · [08 放大](../../papers/08.md)

作者发起并指导研究，ChatGPT 参与推导、形式化、计算与双语写作。未经同行评审，未认定优先权。  
Zijia Zhang initiated and directed the project. ChatGPT assisted the mathematics, formalization, computation and writing. This work has not been peer reviewed.
