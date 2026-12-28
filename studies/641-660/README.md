# 641–660　彼得森副本与交换平衡 / Petersen copies and swap balance

[总目录 · Home](../../README.md) · [621–640](../621-640/README.md)

以下均为在假设的 57 度直径二摩尔图上开展的研究，逐篇列明形式化范围。页数先列正文，再列含附录总数。

Working papers on a hypothetical degree-57 Moore graph of diameter two. Each lists the scope of formal checks. Counts give body pages followed by total pages including appendices.

## 主要结论与适用范围 / Results and scope

从 [第 660 篇中文正文](../660/ZH.md) 或 [the English synthesis](../660/EN.md) 开始。设原图为参数 $(3250,57,0,1)$ 的简单图，$P$ 计无标号诱导彼得森副本。每条非边 $uv$ 对应 3080 个分离三点选择。将相应剩余置换的二循环总数记作 $T_{uv}$，偶置换个数记作 $e_{uv}$。令 $d$ 为两数不相等的非边数。

For each nonedge, count all transpositions in the separated residual permutations and count the even permutations. Write $d$ for the number of tables where those counts differ and $P$ for the number of unlabelled induced Petersen copies in a hypothetical degree-57 Moore graph of diameter two.

$30P+d\ge 128.$

| 非零修正表数上限 / Cap on d | 0 | 3 | 4 | 5 | 7 | 9 | 29 | 36 | 127 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 副本数下界 / Floor on P | 98 | 98 | 90 | 88 | 76 | 25 | 18 | 17 | 1 |

若 $P=0$，则至少有 128 张表失衡。当前证明没有从原图公理给出 $d\le127$。因此彼得森副本的无条件正下界和原图存在性均未解决。

A zero-copy graph would require at least 128 imbalanced tables. These studies do not derive $d\le127$ from the graph axioms. Unconditional positivity and existence of the host remain unresolved.

### 证明路线 / Reading paths

| 篇目 / Studies | 证明任务 / What to check |
|---|---|
| [641](../../papers/641.md)–[643](../../papers/643.md) | 检查边矩形、四度点覆盖及局部反向构造。Edge rectangles, four-direction covers and partial constructions. |
| [644](../../papers/644.md)–[646](../../papers/646.md) | 检查矩阵交换如何排除单项，以及整数二阶矩。Singleton cancellation and integer second moments. |
| [647](../../papers/647.md)–[650](../../papers/650.md) | 检查奇重行的二元投影、孪生行与副本计价。Binary projections, twin rows and incidence charges. |
| [651](../../papers/651.md)–[653](../../papers/653.md) | 不预设交换平衡，证明非负偶基准小于 3080 时至少有 128 张表偏离。At least 128 deviations from every even baseline from 0 through 3078. |
| [654](../../papers/654.md)–[657](../../papers/657.md) | 区分修正的端点和中心，处理方向奇性抵消的情形。Endpoint and center budgets when directional parities cancel. |
| [658](../../papers/658.md)–[660](../../papers/660.md) | 处理非零方向图并合并各分支。Nonzero direction graphs and the combined bounds. |

关键前置结果见 [443](../../papers/443.md)、[621](../../papers/621.md)、[623](../../papers/623.md)、[638](../../papers/638.md)、[639](../../papers/639.md) 和 [640](../../papers/640.md)。这些前置推导仍是新结果的依赖项。

### 复核记录 / Verification

20 份复现包均已在独立目录解压复跑。Lean 4.19.0 检查了 147 条声明。各篇的形式化范围见篇目卡片，以下数字不代表 147 个完整的图论主定理。矩阵翻译、几何构造及部分双计数仍依赖正文论证。共 40 份 PDF，中文正文 60 页、含附录 186 页，英文正文 70 页、含附录 196 页。工作稿未经同行评审。

All 20 archives were replayed in separate directories using Lean 4.19.0 and Python. The 147 checked declarations cover specified lemmas, certificates and implications. Graph-to-matrix translations, geometric constructions and parts of the counting arguments still require the written proofs. These AI-assisted working papers have not been peer reviewed.

| 篇 / Study | Lean 声明 / Declarations | 中文正文 / 总页 | English body / total | 校验清单 / Manifest |
|---:|---:|---:|---:|---|
| [641](../../papers/641.md) | 8 | 3 / 16 | 4 / 17 | [82c5e2e352a2](../641/SHA256SUMS) |
| [642](../../papers/642.md) | 7 | 3 / 8 | 3 / 8 | [a01f4e53b041](../642/SHA256SUMS) |
| [643](../../papers/643.md) | 7 | 3 / 7 | 3 / 7 | [def5fd543014](../643/SHA256SUMS) |
| [644](../../papers/644.md) | 6 | 3 / 8 | 4 / 9 | [fe7230372536](../644/SHA256SUMS) |
| [645](../../papers/645.md) | 7 | 3 / 8 | 4 / 9 | [4980c82af50b](../645/SHA256SUMS) |
| [646](../../papers/646.md) | 6 | 3 / 10 | 3 / 10 | [ae8a6399878c](../646/SHA256SUMS) |
| [647](../../papers/647.md) | 7 | 3 / 7 | 3 / 7 | [31176ef9eca0](../647/SHA256SUMS) |
| [648](../../papers/648.md) | 7 | 3 / 10 | 3 / 10 | [9ae8df5f69bc](../648/SHA256SUMS) |
| [649](../../papers/649.md) | 7 | 2 / 7 | 3 / 8 | [1e4ce63297a2](../649/SHA256SUMS) |
| [650](../../papers/650.md) | 7 | 3 / 9 | 4 / 10 | [27a756d0d56f](../650/SHA256SUMS) |
| [651](../../papers/651.md) | 6 | 3 / 10 | 4 / 11 | [a8fcf69278c5](../651/SHA256SUMS) |
| [652](../../papers/652.md) | 7 | 3 / 10 | 4 / 11 | [07f73f7d662b](../652/SHA256SUMS) |
| [653](../../papers/653.md) | 9 | 3 / 8 | 4 / 9 | [4614535cd38e](../653/SHA256SUMS) |
| [654](../../papers/654.md) | 7 | 3 / 10 | 3 / 10 | [378d2d09b516](../654/SHA256SUMS) |
| [655](../../papers/655.md) | 7 | 3 / 7 | 3 / 7 | [c9afcc8b7ece](../655/SHA256SUMS) |
| [656](../../papers/656.md) | 7 | 3 / 9 | 3 / 9 | [8cd15565c491](../656/SHA256SUMS) |
| [657](../../papers/657.md) | 8 | 3 / 11 | 3 / 11 | [66c2ebd646fc](../657/SHA256SUMS) |
| [658](../../papers/658.md) | 10 | 3 / 9 | 3 / 9 | [40b1d2d8acda](../658/SHA256SUMS) |
| [659](../../papers/659.md) | 8 | 3 / 9 | 4 / 10 | [8d327f3734c5](../659/SHA256SUMS) |
| [660](../../papers/660.md) | 9 | 4 / 13 | 5 / 14 | [06d00884b2d9](../660/SHA256SUMS) |

## [641　彼得森矩形的三圈障碍与局部重数下界](../../papers/641.md)

**A triangle obstruction for Petersen rectangles and local multiplicity bounds**

非边重数全偶时，每条已用边至少过四个副本。再有逐表平衡则 P 至少为35。

With even nonedge counts each used edge lies in at least four copies. Balance in addition gives at least 35 copies.

[中文 PDF](../641/ZH.pdf) · [English PDF](../641/EN.pdf) · [Lean](../641/P641.lean) · [Log](../641/build.log) · [复现包 · Replay](../641/proof.zip)

## [642　四方向顶点上的五圈配对与完全图覆盖](../../papers/642.md)

**Pentagon pairings and complete graph covers at a vertex of degree four**

非边重数全偶时四度点诱导无三圈四点完全图覆盖，每个已用点至少在八个副本内。

Under even nonedge multiplicities each degree-four point yields a triangle-free cover of K4 and every used point lies in at least eight copies.

[中文 PDF](../642/ZH.pdf) · [English PDF](../642/EN.pdf) · [Lean](../642/P642.lean) · [Log](../642/build.log) · [复现包 · Replay](../642/proof.zip)

## [643　从完全图覆盖恢复局部副本族及其奇偶缺口](../../papers/643.md)

**Reconstructing a local family from a complete graph cover and measuring its parity deficit**

由无三圈覆盖构造围长五的部分图，指定副本族恰余 60k 个奇非边。

Triangle-free covers give partial graphs of girth five with exactly 60k odd nonedges for the designated family.

[中文 PDF](../643/ZH.pdf) · [English PDF](../643/EN.pdf) · [Lean](../643/P643.lean) · [Log](../643/build.log) · [复现包 · Replay](../643/proof.zip)

## [644　交换矩阵在五圈上的单项消去障碍](../../papers/644.md)

**A singleton obstruction for commuting matrices on pentagons**

交换矩阵的非边支撑若在外部留有参照路，则每条异常对满足局部度和约束。

A reference path in the exterior forces a local degree-sum test on each nonedge of the commuting support.

[中文 PDF](../644/ZH.pdf) · [English PDF](../644/EN.pdf) · [Lean](../644/P644.lean) · [Log](../644/build.log) · [复现包 · Replay](../644/proof.zip)

## [645　允许内部中点的五圈估计与异常方向预算](../../papers/645.md)

**Pentagon estimates with internal centers and a budget for exceptional directions**

全偶且逐表平衡时，若远点数 r 至多54，则每个伙伴的内部度加 r 和例外方向数至少为62。

Under even multiplicities and table balance, for r at most 54 each partner degree plus r and the exceptional count is at least 62.

[中文 PDF](../645/ZH.pdf) · [English PDF](../645/EN.pdf) · [Lean](../645/P645.lean) · [Log](../645/build.log) · [复现包 · Replay](../645/proof.zip)

## [646　远点邻接的整数二阶矩与九十八个副本的条件下界](../../papers/646.md)

**Integer second moments of remote incidence and a conditional bound of 98 copies**

在逐表平衡且非边重数全偶的分支中，整数二阶矩推出 P 至少98。

Integer second moments give P at least 98 under table balance and even nonedge multiplicities.

[中文 PDF](../646/ZH.pdf) · [English PDF](../646/EN.pdf) · [Lean](../646/P646.lean) · [Log](../646/build.log) · [复现包 · Replay](../646/proof.zip)

## [647　非零奇偶矩阵的两个方向与列重禁区](../../papers/647.md)

**Two orientations of a nonzero parity matrix and a forbidden interval of column weights**

逐表同奇偶且 Z 非零时，若活动点至多216，每列非零重量只能为二或至少54。

Under parity agreement and nonzero Z, support at most 216 forces every active column to have weight two or at least 54.

[中文 PDF](../647/ZH.pdf) · [English PDF](../647/EN.pdf) · [Lean](../647/P647.lean) · [Log](../647/build.log) · [复现包 · Replay](../647/proof.zip)

## [648　外部二重接触与奇偶支撑的孪生行下界](../../papers/648.md)

**Exterior double contacts and a twin-row bound on parity support**

逐表同奇偶且 Z 非零时活动顶点至少102，所有活动列重至少56时 P 至少102。

Under parity agreement, nonzero Z needs 102 active vertices. If all active weights reach 56 then P is at least 102.

[中文 PDF](../648/ZH.pdf) · [English PDF](../648/EN.pdf) · [Lean](../648/P648.lean) · [Log](../648/build.log) · [复现包 · Replay](../648/proof.zip)

## [649　轻列的共同邻点与四点森林约束](../../papers/649.md)

**Common centers of light columns and a four-vertex forest constraint**

逐表同奇偶且 Z 非零时，活动点至多259即推出 P 至少102。

Parity agreement and nonzero Z imply at least 102 copies for support through 259.

[中文 PDF](../649/ZH.pdf) · [English PDF](../649/EN.pdf) · [Lean](../649/P649.lean) · [Log](../649/build.log) · [复现包 · Replay](../649/proof.zip)

## [650　逐副本分摊与交换平衡下的统一下界](../../papers/650.md)

**Charging individual copies and a uniform lower bound under swap balance**

逐表数值平衡时 P 至少98。逐表仅同奇偶且有奇重非边时 P 至少102。

Exact table balance gives at least 98 copies. Parity agreement with an odd nonedge gives at least 102.

[中文 PDF](../650/ZH.pdf) · [English PDF](../650/EN.pdf) · [Lean](../650/P650.lean) · [Log](../650/build.log) · [复现包 · Replay](../650/proof.zip)

## [651　无需交换平衡的奇表计数与缩短码](../../papers/651.md)

**Counting odd tables by shortened codes without swap balance**

若存在奇表，则至少112张。少于116时奇表图只能是两侧二与56的完全二部图。

Nonzero odd-table support costs at least 112 tables. Below 116 only a complete bipartite graph with parts two and 56 survives.

[中文 PDF](../651/ZH.pdf) · [English PDF](../651/EN.pdf) · [Lean](../651/P651.lean) · [Log](../651/build.log) · [复现包 · Replay](../651/proof.zip)

## [652　奇表图的边割约束与一百二十八张表的门槛](../../papers/652.md)

**An edge-cut constraint and a threshold of 128 odd tables**

无需平衡。若有奇表，则奇表总数至少128。

Without balance, a nonzero odd-table count is at least 128.

[中文 PDF](../652/ZH.pdf) · [English PDF](../652/EN.pdf) · [Lean](../652/P652.lean) · [Log](../652/build.log) · [复现包 · Replay](../652/proof.zip)

## [653　任意偶基准下至少一百二十八张异常表](../../papers/653.md)

**At least 128 exceptional tables at every even baseline**

对任意小于3080的非负偶基准，至少128张表偏离它。无需逐表交换平衡。

At least 128 tables differ from any nonnegative even baseline below 3080, without swap balance.

[中文 PDF](../653/ZH.pdf) · [English PDF](../653/EN.pdf) · [Lean](../653/P653.lean) · [Log](../653/build.log) · [复现包 · Replay](../653/proof.zip)

## [654　端点受限的交换修正与稳定副本下界](../../papers/654.md)

**Endpoint-limited swap corrections and a stable copy bound**

修正均偶且非零端点数为 a 时，十倍 P 至少为 18(57-a) 与 16(61-a) 的较小值。

With even corrections on a distinct endpoints, ten times P is at least the smaller of 18(57-a) and 16(61-a).

[中文 PDF](../654/ZH.pdf) · [English PDF](../654/EN.pdf) · [Lean](../654/P654.lean) · [Log](../654/build.log) · [复现包 · Replay](../654/proof.zip)

## [655　奇修正的方向矩阵及六张表以内的分类](../../papers/655.md)

**The direction matrix of odd corrections and classification through six tables**

奇修正不超过28张时方向图对称且为偶度，六张以内只有局部偶度、五圈或六圈三种方向情形。

Up to 28 odd corrections give symmetric even-degree directions. Through six the direction graph is empty, a pentagon or a hexagon.

[中文 PDF](../655/ZH.pdf) · [English PDF](../655/EN.pdf) · [Lean](../655/P655.lean) · [Log](../655/build.log) · [复现包 · Replay](../655/proof.zip)

## [656　角图全偶时的奇表支撑与删点计价](../../papers/656.md)

**Odd-table support and omitted vertex charges under even angle degrees**

有奇表且奇修正角图度全偶时，P 加奇修正端点数至少102。

With an odd table and even degrees in every odd-correction angle graph, P plus the odd endpoint count is at least 102.

[中文 PDF](../656/ZH.pdf) · [English PDF](../656/EN.pdf) · [Lean](../656/P656.lean) · [Log](../656/build.log) · [复现包 · Replay](../656/proof.zip)

## [657　全偶运输计数下的实数守恒与局部修复](../../papers/657.md)

**Real conservation and local recovery when even counts are even**

若每张表的偶运输数都为偶数，则非零修正端点数不超过修正表数，至多六张修正给出 P 至少85。

With all even counts even, correction endpoints cost at most one per table. At most six corrections force at least 85 copies.

[中文 PDF](../657/ZH.pdf) · [English PDF](../657/EN.pdf) · [Lean](../657/P657.lean) · [Log](../657/build.log) · [复现包 · Replay](../657/proof.zip)

## [658　方向圈上的邻域矩形与三轮支撑压缩](../../papers/658.md)

**Neighborhood rectangles on a direction cycle and three rounds of support compression**

至多六张奇修正且方向非零时，至少162个未受奇修正影响的点活动，P 至少53。

At most six odd corrections with nonzero directions force 162 clean active points and at least 53 copies.

[中文 PDF](../658/ZH.pdf) · [English PDF](../658/EN.pdf) · [Lean](../658/P658.lean) · [Log](../658/build.log) · [复现包 · Replay](../658/proof.zip)

## [659　方向圈旁的远点配对与七十六个副本下界](../../papers/659.md)

**Remote pairings beside a direction cycle and a lower bound of 76 copies**

奇修正至多六张且方向图非空时，结合远点配对与圈点关联得 P 至少76。

With at most six odd corrections and nonzero directions, remote pairing and cycle incidence yield at least 76 copies.

[中文 PDF](../659/ZH.pdf) · [English PDF](../659/EN.pdf) · [Lean](../659/P659.lean) · [Log](../659/build.log) · [复现包 · Replay](../659/proof.zip)

## [660　从方向覆盖到交换修正的全局下界表](../../papers/660.md)

**From direction covers to a global table of bounds for swap corrections**

无条件有 30P+d 至少128。非零修正至多七张时 P 至少76，至多36张时至少17。

Unconditionally 30P+d is at least 128. Up to seven nonzero corrections imply at least 76 copies, and up to 36 imply at least 17.

[中文 PDF](../660/ZH.pdf) · [English PDF](../660/EN.pdf) · [Lean](../660/P660.lean) · [Log](../660/build.log) · [复现包 · Replay](../660/proof.zip)
