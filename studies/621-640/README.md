# 621–640　符号、匹配与彼得森计数 / Signs, matchings and Petersen counts

[主页 · Home](../../README.md) · [601–620](../601-620/README.md)

本组研究均以假设的 57 度直径二摩尔图为背景。各篇列明形式化前提与书面证明的边界。研究工作稿，未经同行评审。

Working papers on a hypothetical degree-57 Moore graph of diameter two. See the scope in each paper for the formal inputs and written arguments. No peer review is claimed.

## 修订记录 / Revision history

**第621至624篇第一版含错误，请采用标明第二版的文件。** 一个交替三点组的运输不足以确定六圈边号。第621篇改用拉丁方奇偶性单独排除第620篇的指定分拆。第623篇改用切换证明。第624篇改为比较两个交替三点组。第622篇的谱分类不使用该步骤，其第9节的应用已撤回。

**The first versions of 621 through 624 contain an error. Use Revision 2.** A single alternating transport does not determine the hexagon edge product. The corrections use Latin parity in 621, switching in 623 and disagreement of both alternating transports in 624. The spectral classification in 622 is independent. The application in its Section 9 is withdrawn.

第二版已本地独立重放。下列 SHA-256 为对应第二版校验清单的摘要，用于区分版本。

Revision 2 was independently replayed locally. The following SHA-256 values identify the corrected checksum manifests.

    621    a567c2558f21114ee405fc4148742784c62cd165dc3c0debb962ff440d266bf8
    622    b2a433349b6764829035a980a0167434887327d8482cb64ae688a2d2c301304f
    623    e943379b5bcf9af5099f246119d429a83377c00a6dc8217822c7a6e602f9e5d5
    624    97b26de9e74cad76a242fc45bf7bd3e5b86bbb66c037a837fc5dd753a3059943

## [621　零计数分拆的奇偶障碍与六圈迹定理](../../papers/621.md)

**A parity obstruction and a signed hexagon trace theorem**

修订版用拉丁方奇偶排除第620篇的具体分拆。另证六圈迹定理。撤回单组三点代表六圈边积的说法。

Revised. Latin parity excludes the partitions of Study 620. A separate trace theorem treats hexagons. The single-triple interpretation is withdrawn.

[中文 PDF](../621/ZH.pdf) · [English PDF](../621/EN.pdf) · [Lean](../621/P621.lean) · [Log](../621/build.log) · [复现包 · Reproduce](../621/proof.zip)

## [622　六圈符号恒定时的四次谱分类](../../papers/622.md)

**Quartic spectral classification for uniform signed hexagons**

第二版撤回旧第9节的运输应用。任意边赋号若在每条二步路上的六圈正负差恒定，则全部六圈为正，且赋号可经顶点切换化为常号。

Revision 2 withdraws the old application in Section 9. Constant hexagon excess through each two-edge path forces all hexagons positive and a signing switchable to a constant.

[中文 PDF](../622/ZH.pdf) · [English PDF](../622/EN.pdf) · [Lean](../622/P622.lean) · [Log](../622/build.log) · [复现包 · Reproduce](../622/proof.zip)

## [623　从跨根运输到每条二步路的五圈奇偶](../../papers/623.md)

**Pentagon parity on every two-edge path from transport across roots**

修订版用两种独立奇偶恒等式证明全奇条件下偶格点数在全图必有奇有偶。

Revised. Under all odd concurrent transports the even-cell count takes both parities, by two independent parity identities.

[中文 PDF](../623/ZH.pdf) · [English PDF](../623/EN.pdf) · [Lean](../623/P623.lean) · [Log](../623/build.log) · [复现包 · Reproduce](../623/proof.zip)

## [624　五圈的平方偏差与逐点彼得森计数](../../papers/624.md)

**Squared pentagon deviations and vertexwise Petersen counts**

修订版按两组交替运输的奇偶差异计算修正，得到逐点彼得森计数公式。

Revised. A vertex Petersen formula uses disagreement of both alternating transports in the correction.

[中文 PDF](../624/ZH.pdf) · [English PDF](../624/EN.pdf) · [Lean](../624/P624.lean) · [Log](../624/build.log) · [复现包 · Reproduce](../624/proof.zip)

## [625　由长偶循环异常得到彼得森副本的下界](../../papers/625.md)

**Lower bounds for Petersen copies from exceptional even cycles**

证明 30P+3D+3F 至少为 2548000。若异常三点总数不超过 849333 即得正下界。

The inequality 30P+3D+3F at least 2548000 yields positivity for at most 849333 exceptional triples.

[中文 PDF](../625/ZH.pdf) · [English PDF](../625/EN.pdf) · [Lean](../625/P625.lean) · [Log](../625/build.log) · [复现包 · Reproduce](../625/proof.zip)

## [626　57 点奇三角形代价的最优线性系数](../../papers/626.md)

**The optimal linear penalty for odd triples on 57 points**

确定所有 57 点图上最佳线性系数 271/6859，改进第625篇的异常代价。

Optimal coefficient 271/6859 on all graphs of order 57 improves the exception penalty in Study 625.

[中文 PDF](../626/ZH.pdf) · [English PDF](../626/EN.pdf) · [Lean](../626/P626.lean) · [Log](../626/build.log) · [复现包 · Reproduce](../626/proof.zip)

## [627　异常三点的有向边界与五圈符号重建](../../papers/627.md)

**Directed incidence of exceptional triples and reconstruction of pentagon signs**

异常分离三点的有向关联消去全部彼得森项，在全奇条件下给出非空偶度子图。

Directed exceptional incidences cancel all Petersen terms and yield a nonempty even subgraph under all odd transports.

[中文 PDF](../627/ZH.pdf) · [English PDF](../627/EN.pdf) · [Lean](../627/P627.lean) · [Log](../627/build.log) · [复现包 · Reproduce](../627/proof.zip)

## [628　非边投影与 760 个异常三点的必要性](../../papers/628.md)

**The nonedge projection forces 760 exceptional triples**

非边投影分解无条件迫使 D+F 至少为 760，并限制等号时的重复点对。

Nonedge projection forces at least 760 combined exceptions and restricts repeated pairs at equality.

[中文 PDF](../628/ZH.pdf) · [English PDF](../628/EN.pdf) · [Lean](../628/P628.lean) · [Log](../628/build.log) · [复现包 · Reproduce](../628/proof.zip)

## [629　投影取等的交叉邻接障碍](../../papers/629.md)

**A cross-adjacency obstruction to projection equality**

证明投影秩界不能取等。交叉表与谱界给出 D+F 至少为 761。

Projection equality fails. Cross tables and the spectrum force D+F at least 761.

[中文 PDF](../629/ZH.pdf) · [English PDF](../629/EN.pdf) · [Lean](../629/P629.lean) · [Log](../629/build.log) · [复现包 · Reproduce](../629/proof.zip)

## [630　四点向量分解与彼得森计数的第二个方向](../../papers/630.md)

**Four-point vectors and a second direction for Petersen bounds**

四点列与端点差给出可逐配置检验的秩界。共心全奇时有 2P+D 至少为 784。

Four-point columns and endpoint differences give a configuration-dependent rank test, including 2P+D at least 784 for F zero.

[中文 PDF](../630/ZH.pdf) · [English PDF](../630/EN.pdf) · [Lean](../630/P630.lean) · [Log](../630/build.log) · [复现包 · Reproduce](../630/proof.zip)

## [631　把二元投影还原成原图上的边集](../../papers/631.md)

**Recovering host edges from binary projections**

在原图边上得到两族边集的对称差恒等式。任何未抵消边都证明 P 为正。

Two symmetric differences agree on host edges. Any uncancelled edge forces a Petersen copy.

[中文 PDF](../631/ZH.pdf) · [English PDF](../631/EN.pdf) · [Lean](../631/P631.lean) · [Log](../631/build.log) · [复现包 · Reproduce](../631/proof.zip)

## [632　三个完整匹配的消去与异常族互补](../../papers/632.md)

**Cancellation of three full matchings and complementary exceptions**

完整匹配对称差恢复分离运输的循环图。任取异常族或其补集得到同一边判据。

Full matching differences recover the transport cycle graph. Exceptions and their complement give the same edge test.

[中文 PDF](../632/ZH.pdf) · [English PDF](../632/EN.pdf) · [Lean](../632/P632.lean) · [Log](../632/build.log) · [复现包 · Reproduce](../632/proof.zip)

## [633　非边匹配矩阵的精确实谱与方差界](../../papers/633.md)

**Exact real spectrum and variance bounds for nonedge matchings**

求出匹配矩阵行格拉姆谱并给出逐边彼得森出现次数的方差上界。

The exact row Gram spectrum controls edgewise variance of Petersen occurrences.

[中文 PDF](../633/ZH.pdf) · [English PDF](../633/EN.pdf) · [Lean](../633/P633.lean) · [Log](../633/build.log) · [复现包 · Reproduce](../633/proof.zip)

## [634　匹配映射的二元秩与全部边关系](../../papers/634.md)

**Binary rank and all edge relations of the matching map**

匹配矩阵在二元域上秩恰为 91104。刻画全部行关系与可达边集。

The binary matching rank is 91104, with explicit row relations and image characterization.

[中文 PDF](../634/ZH.pdf) · [English PDF](../634/EN.pdf) · [Lean](../634/P634.lean) · [Log](../634/build.log) · [复现包 · Reproduce](../634/proof.zip)

## [635　十个枢轴生成全部偶边偶度图](../../papers/635.md)

**Ten pivots generate all even-degree graphs of even size**

至多十个共同枢轴足以生成全部偶边偶度目标。自由异常选择无法单独证明正性。

At most ten common pivots generate every even-size even-degree target. Free exception choices alone cannot force positivity.

[中文 PDF](../635/ZH.pdf) · [English PDF](../635/EN.pdf) · [Lean](../635/P635.lean) · [Log](../635/build.log) · [复现包 · Reproduce](../635/proof.zip)

## [636　稀疏非边集合必然留下的匹配边](../../papers/636.md)

**Matching edges that must survive a sparse nonedge set**

非空偶度非边集若至多 56 对，匹配对称差至少有 56 条边。给出 57 对临界结构。

A nonempty even-degree set of at most 56 nonedges leaves at least 56 matching edges, with rigidity at 57 pairs.

[中文 PDF](../636/ZH.pdf) · [English PDF](../636/EN.pdf) · [Lean](../636/P636.lean) · [Log](../636/build.log) · [复现包 · Reproduce](../636/proof.zip)

## [637　五十七对临界情形中的双圈网格](../../papers/637.md)

**Two-cycle grids at the 57-pair boundary**

临界两圈间强制出现最小公倍数长度的轨道，57 对零输出至少需要 33 组三点填充。

At the 57-pair boundary the forced orbits have least-common-multiple lengths, and at least 33 triples are needed.

[中文 PDF](../637/ZH.pdf) · [English PDF](../637/EN.pdf) · [Lean](../637/P637.lean) · [Log](../637/build.log) · [复现包 · Reproduce](../637/proof.zip)

## [638　偶格点数逐中心恒定的完全分类](../../papers/638.md)

**Classification of centrewise uniform even-cell counts**

即便偶格点数只依赖中心，也必处处为 3080，且可以重排邻域使所有非边匹配均偶。

Even-cell counts depending only on the centre must all be 3080. Neighbourhood orders making all matchings even exist in that case.

[中文 PDF](../638/ZH.pdf) · [English PDF](../638/EN.pdf) · [Lean](../638/P638.lean) · [Log](../638/build.log) · [复现包 · Reproduce](../638/proof.zip)

## [639　偶格点数偏离常值所需的顶点支撑](../../papers/639.md)

**Vertex support required for deviations from a constant even-cell count**

任何小于 3080 的偶数基准，其偏离端点至少有 57 个。格点交换修正仅影响 56 个点时即可推出正性。

Deviations from any even baseline below 3080 meet at least 57 vertices, giving positivity when swap corrections touch at most 56.

[中文 PDF](../639/ZH.pdf) · [English PDF](../639/EN.pdf) · [Lean](../639/P639.lean) · [Log](../639/build.log) · [复现包 · Reproduce](../639/proof.zip)

## [640　逐表交换平衡下至少二十四个彼得森副本](../../papers/640.md)

**At least twenty-four Petersen copies under arraywise swap balance**

若每张表二循环总数等于偶格点数，则 P 至少为 24。另有非边经过奇数个副本时至少为 32。逐表条件尚未消除。

Under arraywise swap balance P is at least 24, improving to 32 if a nonedge has odd multiplicity. The balance hypothesis remains.

[中文 PDF](../640/ZH.pdf) · [English PDF](../640/EN.pdf) · [Lean](../640/P640.lean) · [Log](../640/build.log) · [复现包 · Reproduce](../640/proof.zip)
