# 661–680　彼得森副本、奇表与交换修正 / Petersen copies, odd tables and swap corrections

[总目录 · Home](../../README.md) · [641–660](../641-660/README.md) · [第680篇 · Synthesis](../../papers/680.md)

Zijia Zhang · 2026-12-29 · AI 辅助研究工作稿，未经同行评审 · AI-assisted working papers, not peer reviewed

[中文合订本 · 141页](Moore-661-680-ZH.pdf) · [English volume · 151 pages](Moore-661-680-EN.pdf) · [完整复现包 · Replay bundle](Moore-661-680-Verified.zip) · [SHA-256](SHA256SUMS)

## 主要结果 / Main results

设原图是假设的57度直径二摩尔图，$P$ 计按顶点集区分的诱导彼得森副本。每条非边有一张分离运输表。记 $e$ 为其中的偶置换数，$T$ 为二循环总数，$d$ 为 $T$ 与 $e$ 不同的表数，$m$ 为差值是奇数的表数。

在这组工作稿中，我们把第660篇的 $30P+d$ 下界从128提高到722。若 $P=0$，则或者 $m$ 至少722，或者 $m=0$ 且 $d$ 至少1066。两种情况仍待排除。第679篇的322个副本下界要求全部 $e$ 为偶且 $d=0$。

Let $P$ count induced Petersen vertex sets in a hypothetical Moore graph of degree 57 and diameter two. On each nonedge let $e$ count even separated transports and $T$ count their transpositions. The number of nonzero corrections $T-e$ is $d$, of which $m$ are odd.

The bound on $30P+d$ rises from 128 in Study 660 to 722. Zero copies would require at least 722 odd corrections, or entirely even corrections with at least 1066 nonzero. Neither regime is ruled out. The bound of 322 copies in Study 679 assumes both even $e$ throughout and zero corrections.

| 路线 / Argument | 研究稿 / Studies | 结论 / Result |
|---|---|---|
| 奇表与共同覆盖 / Odd tables and common covers | [661](../../papers/661.md)–[665](../../papers/665.md), [675](../../papers/675.md)–[678](../../papers/678.md) | 若有奇表则至少722张 / At least 722 odd tables if any |
| 全偶与谱秩 / Even branch and spectral rank | [666](../../papers/666.md)–[674](../../papers/674.md) | 至少1066张偏离1540 / At least 1066 deviations from 1540 |
| 交集与合并 / Intersections and synthesis | [679](../../papers/679.md)–[680](../../papers/680.md) | 全偶时 $10P+8d≥3220$，两分支均有 $30P+d≥722$ / The first inequality assumes even tables, the second covers both branches |

## 核验范围 / Verification scope

[联合 Lean 源码](Series.lean) · [Axiom log](Series.log) · [复算记录 · Replay log](replay_all.log) · [逐篇校验数据 · Per-study metadata](verification.json)

各篇 Lean 源码共检查135项定理声明，含重复使用的引理。联合文件的 `Bridge.combined` 依赖逐表恒等式、副本双计数及 `Binary`、`EvenBudget` 两组前提。`Bridge.positive` 另要求 $m≤721$ 且 $d≤1065$。部分图论与谱论推导仍由正文承担。尚未证明无条件正性，亦未判定57度摩尔图的存在性。

The 135 theorem declarations checked across individual Lean files include reused lemmas. The linked proof `Bridge.combined` assumes the table identity, copy double counting and the hypotheses in `Binary` and `EvenBudget`. The theorem `Bridge.positive` additionally assumes $m≤721$ and $d≤1065$. Some graph and spectral arguments remain in prose. Unconditional positivity and existence of the host graph remain open here.

将完整复现包解压到空目录，在其中运行下列命令。复算环境为 Lean 4.19.0、Python 3.12.16、PyMuPDF 1.26.6 和 Pillow 13.0.0。

Extract the replay bundle into an empty directory. With these versions and Linux sha256sum available, run

    PAGES=1 sh replay_all.sh
    python bind_volumes.py

## 逐篇目录 / Individual studies

### [661　二元双边消去与异常边的端点乘积界](../../papers/661.md)

**Binary two-sided cancellation and an endpoint product bound**

若奇表图非空，其每条边都受双向端点乘积界约束。

Every edge of the odd-table graph satisfies a two-sided endpoint product bound.

[中文正文](../661/ZH.md) · [English](../661/EN.md) · [中文 PDF](../661/ZH.pdf) · [English PDF](../661/EN.pdf) · [Lean](../661/P661.lean) · [Log](../661/build.log) · [复现包 · Replay](../661/proof.zip)

### [662　奇表图与方向图的共用顶点覆盖](../../papers/662.md)

**A common vertex cover for odd tables and their directions**

若奇表数在一至462之间，度至少30的至多28个点同时覆盖奇表图与方向图。

For one to 462 odd tables, at most 28 vertices of degree at least 30 cover both graphs.

[中文正文](../662/ZH.md) · [English](../662/EN.md) · [中文 PDF](../662/ZH.pdf) · [English PDF](../662/EN.pdf) · [Lean](../662/P662.lean) · [Log](../662/build.log) · [复现包 · Replay](../662/proof.zip)

### [663　从独占邻点恢复覆盖上的有向矩阵](../../papers/663.md)

**Recovering a directed matrix on a cover from private neighbors**

共同覆盖不超过57点时，外部方程等价于 X=BS 和 S 加转置等于内部方向块，S 唯一。

A common cover through size 57 yields a unique directed recovery X=BS with prescribed symmetrization.

[中文正文](../663/ZH.md) · [English](../663/EN.md) · [中文 PDF](../663/ZH.pdf) · [English PDF](../663/EN.pdf) · [Lean](../663/P663.lean) · [Log](../663/build.log) · [复现包 · Replay](../663/proof.zip)

### [664　从重复读数到原图边支撑](../../papers/664.md)

**From repeated readings to support on host edges**

共同覆盖至多29点时，恢复矩阵仅用原图边，行列均偶且方向跨块为零。

For covers through size 29 the recovered matrix lies on host edges, has even margins and kills the direction cross block.

[中文正文](../664/ZH.md) · [English](../664/EN.md) · [中文 PDF](../664/ZH.pdf) · [English PDF](../664/EN.pdf) · [Lean](../664/P664.lean) · [Log](../664/build.log) · [复现包 · Replay](../664/proof.zip)

### [665　小共同覆盖的刚性与464张奇表门槛](../../papers/665.md)

**Rigidity of small common covers and the 464 odd-table threshold**

奇表数为零或至少464，共同覆盖不超过29且方向对称时必为零。

The odd count vanishes or is at least 464. A common cover through 29 with symmetric directions forces zero.

[中文正文](../665/ZH.md) · [English](../665/EN.md) · [中文 PDF](../665/ZH.pdf) · [English PDF](../665/EN.pdf) · [Lean](../665/P665.lean) · [Log](../665/build.log) · [复现包 · Replay](../665/proof.zip)

### [666　任意实偏差的角图守恒与端点预算](../../papers/666.md)

**Angle conservation and endpoint budgets for real deviations**

全偶时实偏差端点数加非零流的逐中心附加项不超过偏差对数。

With even tables the endpoint count plus local flow surcharges is at most the number of deviations.

[中文正文](../666/ZH.md) · [English](../666/EN.md) · [中文 PDF](../666/ZH.pdf) · [English PDF](../666/EN.pdf) · [Lean](../666/P666.lean) · [Log](../666/build.log) · [复现包 · Replay](../666/proof.zip)

### [667　赋号邻接的四次余项与成组谱秩界](../../papers/667.md)

**Quartic residuals of signed adjacency and spectral packet bounds**

不可约对称分支与零比值反对称分支的余项秩至少1426。

The irreducible symmetric and zero-ratio skew branches have residual rank at least 1426.

[中文正文](../667/ZH.md) · [English](../667/EN.md) · [中文 PDF](../667/ZH.pdf) · [English PDF](../667/EN.pdf) · [Lean](../667/P667.lean) · [Log](../667/build.log) · [复现包 · Replay](../667/proof.zip)

### [668　边比值允许的四次分解与实根分类](../../papers/668.md)

**Quartic factorizations and real roots allowed by edge ratios**

对称赋号可约时，合并反号只余八种整根，四种允许实三次族。

Up to sign eight reducible cases survive, four with totally real cubic families.

[中文正文](../668/ZH.md) · [English](../668/EN.md) · [中文 PDF](../668/ZH.pdf) · [English PDF](../668/EN.pdf) · [Lean](../668/P668.lean) · [Log](../668/build.log) · [复现包 · Replay](../668/proof.zip)

### [669　用整数平方证书控制混合谱的重数](../../papers/669.md)

**Integral square certificates for mixed spectral multiplicities**

整根四以外七种的秩至少1103，比值为四的倍数时至少1227。

Seven cases outside root four have rank at least 1103, rising to 1227 for ratios divisible by four.

[中文正文](../669/ZH.md) · [English](../669/EN.md) · [中文 PDF](../669/ZH.pdf) · [English PDF](../669/EN.pdf) · [Lean](../669/P669.lean) · [Log](../669/build.log) · [复现包 · Replay](../669/proof.zip)

### [670　模二特征多项式与整根四的维数障碍](../../papers/670.md)

**Characteristic polynomials modulo two and the root-four obstruction**

实对称余项在实际边比值下秩至少904，四整除时至少1227。

At any actual edge ratio the symmetric residual has rank at least 904, or 1227 for multiples of four.

[中文正文](../670/ZH.md) · [English](../670/EN.md) · [中文 PDF](../670/ZH.pdf) · [English PDF](../670/EN.pdf) · [Lean](../670/P670.lean) · [Log](../670/build.log) · [复现包 · Replay](../670/proof.zip)

### [671　删除1065个顶点后仍有大连通核](../../papers/671.md)

**A large connected core after 1065 vertex deletions**

任删至多1065点后再删至多73点可得最小度13以上的连通诱导子图。

After at most 1065 arbitrary deletions, at most 73 more give a connected induced graph of minimum degree at least 13.

[中文正文](../671/ZH.md) · [English](../671/EN.md) · [中文 PDF](../671/ZH.pdf) · [English PDF](../671/EN.pdf) · [Lean](../671/P671.lean) · [Log](../671/build.log) · [复现包 · Replay](../671/proof.zip)

### [672　交换矩阵在连通核上的传播与边界秩压缩](../../papers/672.md)

**Propagation on a connected core and a boundary rank bound**

连通好点核最小度 k 时，每条非零边界行需至少 k 个异常伙伴，秩至多补集大小加边界行数。

For minimum core degree k each nonzero boundary row needs k partners and rank costs the complement size plus boundary rows.

[中文正文](../672/ZH.md) · [English](../672/EN.md) · [中文 PDF](../672/ZH.pdf) · [English PDF](../672/EN.pdf) · [Lean](../672/P672.lean) · [Log](../672/build.log) · [复现包 · Replay](../672/proof.zip)

### [673　负五圈的局部奇偶与边界覆盖障碍](../../papers/673.md)

**Local parity of negative pentagons and a boundary covering obstruction**

全偶分支若偏差对至多1065，则对称赋号的核内比值被四整除。

At most 1065 deviations in the even branch force a symmetric core ratio divisible by four.

[中文正文](../673/ZH.md) · [English](../673/EN.md) · [中文 PDF](../673/ZH.pdf) · [English PDF](../673/EN.pdf) · [Lean](../673/P673.lean) · [Log](../673/build.log) · [复现包 · Replay](../673/proof.zip)

### [674　全偶分支中至少1066张表偏离1540](../../papers/674.md)

**At least 1066 deviations from 1540 in the even branch**

全偶时至少1066张表偏离1540，且15P+d至少1066。

In the even branch at least 1066 tables deviate from 1540 and 15P+d is at least 1066.

[中文正文](../674/ZH.md) · [English](../674/EN.md) · [中文 PDF](../674/ZH.pdf) · [English PDF](../674/EN.pdf) · [Lean](../674/P674.lean) · [Log](../674/build.log) · [复现包 · Replay](../674/proof.zip)

### [675　逐点删除后的短支撑分类与度数下界](../../papers/675.md)

**Short support classification and degree floors after successive deletions**

删除任意 w 点后以58减 w 为距离，得到短支撑分部分类及长支撑双重度数限制。

After w deletions the distance 58 minus w gives a short support classification and two long support tests.

[中文正文](../675/ZH.md) · [English](../675/EN.md) · [中文 PDF](../675/ZH.pdf) · [English PDF](../675/EN.pdf) · [Lean](../675/P675.lean) · [Log](../675/build.log) · [复现包 · Replay](../675/proof.zip)

### [676　最大度删除的二十层整数证书](../../papers/676.md)

**A twenty-level integer certificate for maximum-degree deletion**

奇表至多720时，十九步后若非空则余边至多256且最大度至少25。

With at most 720 odd tables, a nonempty remainder after nineteen steps has at most 256 edges and maximum degree at least 25.

[中文正文](../676/ZH.md) · [English](../676/EN.md) · [中文 PDF](../676/ZH.pdf) · [English PDF](../676/EN.pdf) · [Lean](../676/P676.lean) · [Log](../676/build.log) · [复现包 · Replay](../676/proof.zip)

### [677　最大度的反向约束与十九点奇表覆盖](../../papers/677.md)

**Backward constraints on maximum degree and a nineteen-point cover**

奇表至多720时，任意最大度删除均产生至多十九点的覆盖。

With at most 720 odd tables every maximum-degree deletion sequence gives a cover of size at most nineteen.

[中文正文](../677/ZH.md) · [English](../677/EN.md) · [中文 PDF](../677/ZH.pdf) · [English PDF](../677/EN.pdf) · [Lean](../677/P677.lean) · [Log](../677/build.log) · [复现包 · Replay](../677/proof.zip)

### [678　两层邻点计费排除720张以内的非零奇表](../../papers/678.md)

**Two-layer neighbor accounting excludes nonzero odd counts through 720**

奇表数非零则至少722。

Any positive odd-table count is at least 722.

[中文正文](../678/ZH.md) · [English](../678/EN.md) · [中文 PDF](../678/ZH.pdf) · [English PDF](../678/EN.pdf) · [Lean](../678/P678.lean) · [Log](../678/build.log) · [复现包 · Replay](../678/proof.zip)

### [679　彼得森副本交集的闭包与全偶分支的322界](../../papers/679.md)

**Closure of Petersen intersections and the bound 322 in the even branch**

全偶分支有10P+8d至少3220，无修正时至少322个副本。

In the even branch 10P+8d is at least 3220, giving 322 copies under zero correction.

[中文正文](../679/ZH.md) · [English](../679/EN.md) · [中文 PDF](../679/ZH.pdf) · [English PDF](../679/EN.pdf) · [Lean](../679/P679.lean) · [Log](../679/build.log) · [复现包 · Replay](../679/proof.zip)

### [680　彼得森计数与交换修正的722界及两分支定理](../../papers/680.md)

**The 722 bound and a two-branch theorem for Petersen counts and exchange corrections**

至少722张表偏离1540且30P+d至少722。零副本要求至少722张奇修正，或全偶且至少1066张非零修正。

At least 722 deviations force 30P+d at least 722. Zero copies require 722 odd corrections or entirely even corrections with 1066 nonzero.

[中文正文](../680/ZH.md) · [English](../680/EN.md) · [中文 PDF](../680/ZH.pdf) · [English PDF](../680/EN.pdf) · [Lean](../680/P680.lean) · [Log](../680/build.log) · [复现包 · Replay](../680/proof.zip)
