# 跨根非线性约束与彼得森子图数 · Studies 401–420

Zijia Zhang · 2026 年 12 月 21 日 · 未经同行评审的研究工作稿。ChatGPT 协助研究、写作及形式化。

## 如何理解结果

假设存在 57 度直径二摩尔图。P 表示无标号彼得森子图的副本数，g = 266266000 − P。若某根的分支匹配闭路群含奇置换，则 g ≥ 1688。无论是否出现奇置换，工作稿都得到 g = 0 或 g ≥ 1050。证明以本系列的书面引理与有限检验为前提。数字是必要条件，并无达到这些值的构造。

- [第 420 篇](../../papers/420.md) 先从奇根出发，经两层计数与相邻边的亏量得到 1688。这部分独立于六标号计算、混合符号定理和群分类。P ≥ 266264313 时所有闭路群都包含于交错群，排除任何一个根的完整群为对称群。
- 第二部分要用 [第 353 篇](../../papers/353.md) 的五圈混合符号下界、第 406 篇的符号修正和第 414、415 篇的有限排除。第 419 篇把缺陷分量放回原图，给出百点下界。第 420 篇合并得到禁区 266264951 至 266265999，两端都包含。
- 只有使用 [第 351 篇](../../papers/351.md) 的分类才把全偶进一步写成每个根的群恰为 A₅₆。尚未证明 P 达到条件排除所需的下界，没有排除 g=0，也未判定摩尔图存在性。引用的前置稿仍待独立审查。未完成全面的新颖性检索。

## 证据与复现

在解压根目录运行 `sh replay-all.sh`，需要 Lean 4.19.0、Python 3 和 sha256sum。逐篇核对校验和、Lean 输出与脚本结果，再从指定源码提取定理，加入 Joint/Bridge.lean，比较重建文件并复跑联合证明。每篇目录的 proof.zip 也可独立解压运行 `sh replay.sh`。GitHub 目录中的 proof.zip 为本合订包。目录中的中英文合订 PDF 另列，包内含各篇单独 PDF。

共 83 条逐篇 Lean theorem 声明。联合定理 Assembly.joint 的输入包括计数恒等式、奇根资料、五圈符号下界和缺陷分量资料。Lean 检查这些条件到数值结论的推理。请直接阅读 OddData、ComponentData 和 joint 的类型，尤其注意它们仍要求图论前提。联合文件还有四条定理，其中三条对外的结论打印公理依赖。单篇的公理输出各自见 build.log。

| 篇号 | Lean 与计算所查内容 | 仍需审查的书面部分 |
|---|---|---|
|401–405|双向恢复与逆、矩形计数、截面算术、界值和分支排除|邻接网格、彼得森对应、秩一与短圈几何|
|406–410|移动点计数、谱重数、有限域表、乘积及门槛|五圈运输、远区谱分解、符号变换与前置稿|
|411–413|共轭、度数容量、碰撞与整除|从真实匹配到支撑图、棱柱定向、四圈排除|
|414–415|逆置换、匹配障碍、三角复合、分支合并。Python 两种枚举交叉核对|穷举的模型、完备性与程序正确性，Lean 未执行穷举|
|416–418|星的权和、邻点度数、双向注入后的计数、整除|七个链接、五圈注入、零格与路径结构|
|419–420|外部点预算、有限区间、奇根及全偶两条计费链|原图到计数参数的归约及谱迹前提|

## English guide

Assume a Moore graph of degree 57 and diameter two. For the number P of Petersen copies let g = 266266000 − P. An odd transport at any root forces g ≥ 1688. In all cases the manuscripts derive g = 0 or g ≥ 1050. The first implication needs neither the six-label enumeration nor the earlier group classification. The second uses the mixed-bit result in Study 353 and the finite exclusions in Studies 414–415. Conditional exclusion of symmetric holonomy requires P ≥ 266264313. No argument forces this hypothesis. The zero case and the existence problem are unresolved here.

Run `sh replay-all.sh` after extraction with Lean 4.19.0, Python 3 and sha256sum. The archive includes the individual papers and proofs, 83 per-study theorem declarations, two independent finite searches for the octahedral case, a joint source generator and a conditional Lean theorem. Read the hypotheses of Assembly.joint and the structures OddData and ComponentData. The correspondence between graphs and numerical records, prior papers, spectral arguments and the completeness of the Python searches require independent review. The combined Lean proof verifies implications from explicit inputs. These are working papers, not peer reviewed. Research, writing and formalization assisted by ChatGPT.
