# 彼得森副本的下界与七度子图的上界 · Studies 441–460

Zijia Zhang · 2026 年 12 月 22 日 · 未经同行评审的研究稿。ChatGPT 协助研究、写作与形式化。

[中文合订本](ZH.pdf) · [English volume](EN.pdf) · [联合证明](Combined.lean) · [复现包](proof.zip) · [第 460 篇](../../papers/460.md)

## 主要结论

假设存在 57 度直径二摩尔图。设 P 为无标号彼得森子图数，H 为无标号七度直径二摩尔子图数，g = 266266000 − P。第 460 篇得到

    1547070 H ≤ 34021 P
    11018700 H ≤ 234684 P + 18721614 g
    H ≤ 5852966

因此每给定 H 的下界就能得到 P 的下界。例如 H 至少五百万时，P 至少为 227369860。没有证明 H 为正。若 H 恰等于 5852966，两式只留下 266157612 至 266157614 三个整数作为 P 的候选值。未给出取等构造。

[第 440 篇](../../papers/440.md) 排除对称闭路群的充分条件为 P ≥ 266257989。要单凭本轮第一式推出这个条件，H 需至少为 5855174，已大于第三式的上限。第二式还说明，处在该条件内时 H 至多为 5684560。不能靠提高 H 的下界单独走通这条路线。这并不排除 P 通过其他论证达到该区间。

## 阅读路线与复核重点

| 篇号 | 结果 | 需要书面或计算复核的步骤 |
|---|---|---|
| [441](../../papers/441.md)–[446](../../papers/446.md) | 独立三点的邻域运输、六圈补全、非边守恒与异色重复下界 | 六圈和二循环的对应。第 446 篇的两个 56 阶例子只满足局部条件 |
| [447](../../papers/447.md)–[449](../../papers/449.md) | 七度子图交叠、未饱和五圈的投影、十二重副本的三十行限制 | 七度图的唯一性和标准模型计数，第 426 篇的覆盖构造 |
| [450](../../papers/450.md)–[452](../../papers/452.md)、[457](../../papers/457.md) | 未饱和五圈上十二重副本的个数上界 | 行权分摊、类的划分、三个标号同时出现时的整除冲突 |
| [453](../../papers/453.md)–[456](../../papers/456.md)、[458](../../papers/458.md) | 饱和五圈上的局部交换约束和不同类所占的不交行 | 第 422 篇的混合五圈，第 428–429 篇的七标号排除。第 455 篇复跑两种枚举 |
| [459](../../papers/459.md)–[460](../../papers/460.md) | 跨五圈的计数转移、双边约束与 H 的上界 | 局部记录由原图产生的证明和源、目标间的双计数 |

## 复现

解压 proof.zip，在根目录运行 `sh replay-all.sh`。使用 Linux x86-64 上的 Lean 4.19.0、Python 3.10 以上版本、sha256sum 和 diff。脚本验证文件校验和，逐篇重跑 Lean 与 Python 并比较日志，再重建联合源码、逐字比较并检查联合证明。各篇子目录的 proof.zip 也可独立解压运行 `sh replay.sh`。合订 PDF 单列，整包内有全部单篇 PDF。

20 篇共 63 条 Lean 定理声明。Joint/assemble.py 拼接第 458–460 篇的源码，另加 Bridge.lean 中三条定理。请检查 Assembly23.Full、Partial 和 joint。联合证明对两组任意长度的局部记录逐项求和，证明从所列条件到终值的推论。它没有从邻接公理构造记录。记录类型的大小界、无失败时的类限制、未饱和圈的类型表和总转移不等式仍是输入。第 455 篇的枚举完备性没有在 Lean 内证明。未作全面优先权检索。

## English guide

For a hypothetical Moore graph of degree 57 and diameter two, let P count Petersen copies, H count degree-seven Moore copies, and g be the shortfall of P from 266266000. All counts are unlabelled. The inequalities above give a global lower bound for P in terms of H and an upper bound of 5852966 for H. At that cap the two inequalities leave only three integer possibilities for P, from 266157612 to 266157614. No example attaining the cap is known from this work.

The bound alone does not force P positive. The value of H needed for the first inequality alone to imply the threshold of Study 440 exceeds our cap. We neither rule out a holonomy group unconditionally nor decide existence. The examples in Study 446 concern a local relaxation only.

Extract the archive and run `sh replay-all.sh` with Lean 4.19.0 on Linux x86-64, Python 3.10 or newer, sha256sum and diff. Each of the twenty proof archives also supports `sh replay.sh`. The combined proof joins Studies 458–460 with three additional theorems. It sums local records of arbitrary list length, assuming their stated constraints and the global incidence relations. The 63 individual theorem declarations and the joint check do not constitute a formal derivation from graph axioms. The geometric reductions, uniqueness input, and completeness of the finite search in Study 455 require independent review. Research, writing and formalization assisted by ChatGPT. Working papers, not peer reviewed.
