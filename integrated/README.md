[返回原系列 · Original series](../README.md)

# 随机捷径与摩尔图 · Stochastic shortcuts and Moore graphs

**Zijia Zhang**　·　整合工作稿 I–XIII　·　2026-12-22

[原稿 1–580 与卷次对照表 · Source concordance](source-index.csv)

全套 13 卷，每种语言 154 页，含原稿索引。第 I–IV 卷研究随机捷径，第 V 卷从单位边收益过渡到直径二图。第 VI–VIII 卷以独立集为起点，第 IX–XI 卷从分支匹配与短圈出发，第 XII–XIII 卷研究指定子图的补全和五圈着色。

The thirteen papers cover the main themes of drafts 1–580. Each includes separate Chinese and English texts, proof sources, logs and a reproducible supplement. The concordance records the source numbers. Some drafts contribute context or open questions only.

| 卷 | 论文 · Paper | 原稿 | 页数 | PDF | 复现 |
|---|---|---:|---:|---|---|
| I | [两条随机捷径的首次布局转变](01/README.md) <br> The first transition for two random shortcuts | 1–3 | 12 | [中文](01/ZH.pdf) · [EN](01/EN.pdf) | [Lean](01/lean/) · [ZIP](01/reproduce.zip) |
| II | [三条随机捷径的全局回归](02/README.md) <br> Global re-entry with three random shortcuts | 4–8 | 14 | [中文](02/ZH.pdf) · [EN](02/EN.pdf) | [Lean](02/lean/) · [ZIP](02/reproduce.zip) |
| III | [连续极限与低概率下的最优三捷径](03/README.md) <br> Continuum limits and optimal triples at low availability | 9–12 | 17 | [中文](03/ZH.pdf) · [EN](03/EN.pdf) | [Lean](03/lean/) · [ZIP](03/reproduce.zip) |
| IV | [三捷径的局部相变与开通预算](04/README.md) <br> A local transition and probability budgets for shortcuts | 13–42 | 9 | [中文](04/ZH.pdf) · [EN](04/EN.pdf) | [Lean](04/lean/) · [ZIP](04/reproduce.zip) |
| V | [从最短路到摩尔图的独立集](05/README.md) <br> From shortest paths to cocliques in Moore graphs | 43–72 | 9 | [中文](05/ZH.pdf) · [EN](05/EN.pdf) | [Lean](05/lean/) · [ZIP](05/reproduce.zip) |
| VI | [紧交换、平面与两种中心补全](06/README.md) <br> Tight exchanges, planes and two centre completions | 73–180 | 16 | [中文](06/ZH.pdf) · [EN](06/EN.pdf) | [Lean](06/lean/) · [ZIP](06/reproduce.zip) |
| VII | [外部图的谱分解与边界恢复](07/README.md) <br> Spectral decomposition and boundary recovery | 181–252 | 13 | [中文](07/ZH.pdf) · [EN](07/EN.pdf) | [Lean](07/lean/) · [ZIP](07/reproduce.zip) |
| VIII | [四百点设计的平面缺数与投影](08/README.md) <br> Plane defects and projections in designs on 400 points | 253–300 | 10 | [中文](08/ZH.pdf) · [EN](08/EN.pdf) | [Lean](08/lean/) · [ZIP](08/reproduce.zip) |
| IX | [分支闭路群与锐传递障碍](09/README.md) <br> Branch holonomy and sharply transitive sets | 301–351 | 10 | [中文](09/ZH.pdf) · [EN](09/EN.pdf) | [Lean](09/lean/) · [ZIP](09/reproduce.zip) |
| X | [三角奇偶与真实匹配的边界](10/README.md) <br> Triangle parity and the boundary of genuine matchings | 352–400 | 10 | [中文](10/ZH.pdf) · [EN](10/EN.pdf) | [Lean](10/lean/) · [ZIP](10/reproduce.zip) |
| XI | [五圈、六圈与彼得森副本计数](11/README.md) <br> Counting Petersen copies through pentagons and hexagons | 401–480 | 13 | [中文](11/ZH.pdf) · [EN](11/EN.pdf) | [Lean](11/lean/) · [ZIP](11/reproduce.zip) |
| XII | [指定子图下的摩尔补全方程](12/README.md) <br> Moore completion equations for marked subgraphs | 481–540 | 11 | [中文](12/ZH.pdf) · [EN](12/EN.pdf) | [Lean](12/lean/) · [ZIP](12/reproduce.zip) |
| XIII | [五圈着色的缺额与 542 点门槛](13/README.md) <br> Colour deficits on a pentagon and the 542-point threshold | 541–580 | 10 | [中文](13/ZH.pdf) · [EN](13/EN.pdf) | [Lean](13/lean/) · [ZIP](13/reproduce.zip) |

## 如何使用这些结果 · Scope

- 第 IV 卷证明两个指定坐标盒内的相变。第 31 稿的完整原始证明包仍有缺口，尚不能用该结论排除盒外布局。
- 第 V 卷的 [399 与 401 补证](05/lean/Deletion.lean) 还刻画了唯一扩充与唯一删除。第 V–VI 卷分别区分独立集大小、替换规模与交换分量大小。第 VII 卷的 32 个精确覆盖实例已有内核证明，几何到候选表的转换另依赖书面归约与程序。
- 第 VIII 卷的 302 是点线设计中的可达端点。更强的条件界与第 IX 卷的候选群排除仍有独立计算前提。
- 第 XIII 卷的 542 点门槛以指定五圈和均衡保色为前提。[Strength.from542](13/lean/Threshold.lean) 说明了实际形式化的结论。

The index covers all 580 numbers. A source entry does not imply an independent proof of every claim in that draft. Volume IV proves a local switch. Volume VII checks all 32 fixed cover instances in the kernel. Volume IX separates the finite search premise from its consequences. Volume XIII proves the threshold under balanced colour preservation. No existence or nonexistence result for the degree-57 Moore graph is claimed.

各卷分别列明书面证明、程序复算与 Lean 核验的范围。原稿 561–580 在本系列中按整合卷提供。原目录和历史编号保留。作者发起并指导研究，ChatGPT 参与推导、形式化、复算与双语写作。工作稿未经同行评审，未作优先权认定。

Zijia Zhang initiated and directed the research. ChatGPT assisted with derivations, formalization, computations and bilingual writing. These working papers have not been peer reviewed. No claim of priority is made.
