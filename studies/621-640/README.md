# 621–640　符号、匹配与彼得森计数 / Signs, matchings and Petersen counts

[主页 · Home](../../README.md) · [601–620](../601-620/README.md)

本组研究均以假设的 57 度直径二摩尔图为背景。各篇列明形式化前提与书面证明的边界。研究工作稿，未经同行评审。

Working papers on a hypothetical degree-57 Moore graph of diameter two. See the scope in each paper for the formal inputs and written arguments. No peer review is claimed.

## 修订记录 / Revision history

**第621、623、624篇第一版有误，请采用标明第二版的文件。** 一个交替三点组的运输不足以确定六圈边号。第621篇改用拉丁方奇偶性单独排除第620篇的指定分拆。第623篇改用切换证明。第624篇改为比较两个交替三点组。第622篇的谱分类不使用该步骤。

**The first versions of 621, 623 and 624 contain an error. Use Revision 2.** A single alternating transport does not determine the hexagon edge product. The corrections use Latin parity in 621, switching in 623 and disagreement of both alternating transports in 624. The spectral classification in 622 is independent.

第二版已本地独立重放。下列 SHA-256 为对应第二版校验清单的摘要，用于区分版本。

Revision 2 was independently replayed locally. The following SHA-256 values identify the corrected checksum manifests.

    621    a567c2558f21114ee405fc4148742784c62cd165dc3c0debb962ff440d266bf8
    623    e943379b5bcf9af5099f246119d429a83377c00a6dc8217822c7a6e602f9e5d5
    624    97b26de9e74cad76a242fc45bf7bd3e5b86bbb66c037a837fc5dd753a3059943

## [621　带符号六圈与零计数例子的矩阵障碍](../../papers/621.md)

**A signed hexagon obstruction to a zero-count example**

第 620 篇的具体循环分拆无法整体实现。任意边赋号下至少有一条二步路所经过的正负六圈数不同。尚未排除其他 P=0 分拆。

The specific partitions in Study 620 cannot coexist. Every edge signing has an unbalanced two-edge path for signed hexagons. Other zero-count partitions remain possible at this stage.

[中文 PDF](../621/ZH.pdf) · [English PDF](../621/EN.pdf) · [Lean](../621/P621.lean) · [Log](../621/build.log) · [复现包 · Reproduce](../621/proof.zip)

## [622　六圈符号恒定时的四次谱分类](../../papers/622.md)

**Quartic spectral classification for uniform signed hexagons**

任意边赋号若在每条二步路上的六圈正负差恒定，则全部六圈为正，且赋号可经顶点切换化为常号。

Constant hexagon excess through each two-edge path forces all hexagons positive and a signing switchable to a constant.

[中文 PDF](../622/ZH.pdf) · [English PDF](../622/EN.pdf) · [Lean](../622/P622.lean) · [Log](../622/build.log) · [复现包 · Reproduce](../622/proof.zip)

## [623　从跨根运输到每条二步路的五圈奇偶](../../papers/623.md)

**Pentagon parity on every two-edge path from transport across roots**

全奇共心运输迫使每个角的负五圈数为奇，从而偶格点数不能恒定。

All odd concurrent transports force odd negative pentagon counts at every angle and nonuniform even-cell counts.

[中文 PDF](../623/ZH.pdf) · [English PDF](../623/EN.pdf) · [Lean](../623/P623.lean) · [Log](../623/build.log) · [复现包 · Reproduce](../623/proof.zip)

## [624　五圈的平方偏差与逐点彼得森计数](../../papers/624.md)

**Squared pentagon deviations and vertexwise Petersen counts**

把每点的彼得森副本数化为端点五圈平方和与中心格点修正之差。

Vertex Petersen counts follow from endpoint pentagon squares and centred cell corrections.

[中文 PDF](../624/ZH.pdf) · [English PDF](../624/EN.pdf) · [Lean](../624/P624.lean) · [Log](../624/build.log) · [复现包 · Reproduce](../624/proof.zip)
