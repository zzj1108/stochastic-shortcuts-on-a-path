# 饱和、奇闭路与彼得森子图数 · Studies 421–440

Zijia Zhang · 2026 年 12 月 22 日 · 未经同行评审的研究稿。ChatGPT 协助研究、写作与形式化。

## 主要结果

假设 G 为 57 度直径二摩尔图，P 为其中无标号彼得森子图数。记 g = 266266000 − P。在某个根上，若沿分支匹配闭路得到的置换中有奇置换，就称其为奇根。

[第 440 篇](../../papers/440.md) 推出，只要有一个奇根，就有 g ≥ 8012。[第 420 篇](../../papers/420.md) 的对应下界为 1688。逆否命题是 P ≥ 266257989 时，所有根的闭路群都包含于 A₅₆，因此每一根都排除 S₅₆。若要断言这时各群恰为 A₅₆，还要用 [第 351 篇](../../papers/351.md) 的分类。尚未证明 P 必达到该阈值。特别地，1050 ≤ g ≤ 8011 时仅推出全偶，不能据此排除这段副本数。

本组工作分两部分。读者若关心闭路群可直接从 [第 431 篇](../../papers/431.md) 读起。

- 第 421–430 篇考察饱和五圈与完全饱和情形。由五圈外部的正交表研究中点运算、封闭标号集与七度摩尔子图。在完全饱和假设下，[第 430 篇](../../papers/430.md) 给出每个五圈至多属于 123 个七度摩尔子图的上界。这一路使用第 428 篇的有限搜索。
- 第 431–435 篇从 [第 359 篇](../../papers/359.md) 的符号关系出发，把五圈符号分解到奇根的转角，再限制缺陷五圈所覆盖的点数。第 436–440 篇分别统计双偶边、触及奇根的边和其中的双奇边。双奇边的额外贡献处理了 38 个奇根的临界值。这一路不要求完全饱和，也不依赖第 428 篇的搜索。

## 核验范围

解压合订包后在根目录运行 `sh replay-all.sh`，使用 Lean 4.19.0、Python 3、sha256sum 和 diff。它核对校验和，逐篇复跑 Lean 和计算脚本，重建 Joint/Combined.lean 并与存档逐字比较，再复跑联合证明。每篇目录内的 proof.zip 也可独立解压运行 `sh replay.sh`。本目录的 proof.zip 含各篇单独的中英文 PDF，带书签的两本合订 PDF 另列。

各篇合计 73 条 Lean theorem 声明。Joint/assemble.py 从第 435–440 篇提取源码，并加入 Joint/Bridge.lean 的两条定理。请核对 Assembly22.Region、Assembly22.Counts 与 Assembly22.joint 的类型。联合定理从明确列出的计数条件推出 8012 和相应的逆否阈值。其输入仍包括边数界、邻域矩、转角区域的见证以及五圈统计等，尚未在 Lean 中从摩尔图公理构造这些输入。

| 篇号 | 核验内容 | 仍依赖书面论证或计算的部分 |
|---|---|---|
|421–425|表的计数、中点与模运算限制、闭合规模|五圈外部几何与子图重建|
|426–430|覆盖规模、局部支撑、七标号障碍与关联上界|覆盖对应、枚举模型与第 428 篇两种 Python 搜索的完备性|
|431–435|符号恒等式、边界计数、区域不等式和有限取值|此前各稿的符号表示及其在邻域间的传递|
|436–440|边的分摊、矩界、整数区间与最终阈值|真实匹配与五圈统计的对应、此前各稿的图论下界|

这些工作稿没有判定摩尔图的存在性，没有无条件排除候选群，也没有给出达到 8012 的例子。未完成全面的新颖性检索。

## English guide

Assume a Moore graph of degree 57 and diameter two. Let P count unlabelled Petersen copies and put g = 266266000 − P. If any root admits odd transport along a closed walk of branch matchings, Study 440 gives g ≥ 8012, improving the bound of 1688 in Study 420. Thus P ≥ 266257989 forces every holonomy group into A₅₆. Identifying the group with A₅₆ also uses Study 351. We have no proof of the required lower bound on P. No candidate is eliminated unconditionally, and the existence question remains open in this work.

Studies 421–430 analyse saturated pentagons, midpoint operations and closed sets of labels. The bound of 123 degree-seven Moore subgraphs per pentagon assumes full saturation and uses the finite search in Study 428. Studies 431–440 are independent of that search. They convert sign information at turns into restrictions on the region covered by deficient pentagons. Extra weight on edges joining two odd roots improves the estimate in the critical case of 38 odd roots.

After extraction run `sh replay-all.sh` with Lean 4.19.0, Python 3, sha256sum and diff. The archive contains the individual bilingual papers, proofs, logs and computational checks. Each local proof.zip may also be replayed independently with `sh replay.sh`. The two bookmarked volumes are separate. The 20 papers contain 73 Lean theorem declarations. The combined file imports the arguments of Studies 435–440 by source assembly and adds two theorems. Inspect Assembly22.Region, Assembly22.Counts and Assembly22.joint for the precise hypotheses. Lean checks the implication from the supplied inequalities and witnesses. The reduction from graph axioms to these inputs, earlier manuscripts and the completeness of the Python searches require independent review. These working papers have not been peer reviewed. Research, writing and formalization assisted by ChatGPT.
