# 621–640　符号、匹配与彼得森计数 / Signs, matchings and Petersen counts

[主页 · Home](../../README.md) · [601–620](../601-620/README.md)

本组研究均以假设的 57 度直径二摩尔图为背景。各篇列明形式化前提与书面证明的边界。研究工作稿，未经同行评审。

Working papers on a hypothetical degree-57 Moore graph of diameter two. See the scope in each paper for the formal inputs and written arguments. No peer review is claimed.

## 本组结论与适用条件 / Results and assumptions

以 P 计假想 57 度直径二摩尔图中的无标号彼得森副本。每张表对应一个非边，T 计其 3,080 个分离运输中所有二循环，e 计其中偶置换的个数。这里用 e 的定义贯穿各篇，矩阵和辅助量的字母在各篇局部使用。

Let P count unlabelled Petersen copies in a hypothetical degree-57 diameter-two Moore graph. At each nonedge T totals all transpositions among the 3,080 separated transports and e counts even permutations. Other auxiliary symbols are local to each study.

| 结论 / Result | 前提 / Hypotheses | 证明入口 / Where to read |
| --- | --- | --- |
| e 必处处为 3,080 / Every e equals 3,080 | e 只依赖中心 / e depends only on the centre | [638](../../papers/638.md) |
| 偏离 1,540 的非边涉及至少 57 个端点 / At least 57 vertices meet deviations from 1,540 | 仅原图参数 / Host parameters only | [639](../../papers/639.md) |
| P ≥ 1 | T 与 e 不等的非边总共至多涉及 56 个端点 / Discrepancies touch at most 56 vertices | [639 §7](../639/EN.md) |
| P ≥ 24 | 每张表 T = e / Exact balance in every array | [640](../../papers/640.md) |
| P ≥ 32 | 每张表 T 与 e 同奇偶，且某非边经过奇数个副本 / Parity agreement everywhere and odd multiplicity somewhere | [640 §4](../640/EN.md) |

**缺口仍在逐表条件。** 单个 54 循环与两个 27 循环都没有二循环，但是只在后者取偶号。一个二循环加一个 52 循环、一个二循环加两个 26 循环都有一次交换，只有前者取偶号。因此不能用总交换数替代 e。我们未证明无条件 P ≥ 1，也未解决该摩尔图是否存在。

**The array condition remains open.** A 54-cycle and two 27-cycles have no swaps but opposite signs. A transposition with a 52-cycle and a transposition with two 26-cycles each have one swap, again with opposite signs. Swap counts alone do not determine e. Neither unconditional positivity nor existence of the host has been established.

### 阅读顺序 / Reading paths

- [621](../../papers/621.md) → [623](../../papers/623.md) → [638](../../papers/638.md) → [639](../../papers/639.md) → [640](../../papers/640.md) 为主线。[622](../../papers/622.md) 的谱分类用于第 638 篇的对称分支，共心奇偶的原始拉丁方证明见 [352](../../papers/352.md)，交换计数见 [443](../../papers/443.md)。
- [624](../../papers/624.md)–[630](../../papers/630.md) 给出逐点计数、异常代价、二元投影和秩界。第 628–629 篇对异常总数给出的是下界，不能直接代入第 625–626 篇需要控制上界的项。
- [631](../../papers/631.md)–[637](../../papers/637.md) 从原图上的匹配边出发，给出另一套正性检验及其局限。第 635 篇明确区分任意选择三点与真实运输决定的选择。

The direct argument runs through 621, 623 and 638–640, using the symmetric classification in 622, the Latin argument in 352 and the count in 443. Studies 624–630 develop vertex and rank bounds. The lower bounds on exceptions in 628–629 cannot replace the upper estimates needed for positivity in 625–626. Studies 631–637 give alternative matching tests and distinguish free choices from actual transports.

### 核验记录 / Verification record

各篇分别运行 Lean 4.19.0、独立计算与 PDF 逐页渲染检查，再在空目录从复现包重放并比对结果。形式化范围由每篇末节和 Lean 命题的具体前提界定。图论归约、谱论证等仍含书面证明。下表将正文页数与含附录总页数分列，最后一列是校验清单的 SHA-256 前缀。

Each study was built with Lean 4.19.0, checked computationally, rendered page by page and replayed from its archive in a fresh directory. Formal coverage is set by the actual Lean hypotheses and each final scope section. Graph reductions and spectral arguments include written proofs. Page counts show body and total separately. The final column identifies each checksum manifest.

| 篇 / Study | 中文正文 / 总页 | EN body / total | Axiom reports | SHA-256 |
| --- | ---: | ---: | ---: | --- |
| [621](../../papers/621.md) | [5 / 40](../621/ZH.pdf) | [6 / 41](../621/EN.pdf) | [11](../621/build.log) | [a567c2558f21](../621/SHA256SUMS) |
| [622](../../papers/622.md) | [4 / 31](../622/ZH.pdf) | [6 / 33](../622/EN.pdf) | [7](../622/build.log) | [b2a433349b67](../622/SHA256SUMS) |
| [623](../../papers/623.md) | [3 / 17](../623/ZH.pdf) | [4 / 18](../623/EN.pdf) | [5](../623/build.log) | [e943379b5bcf](../623/SHA256SUMS) |
| [624](../../papers/624.md) | [3 / 11](../624/ZH.pdf) | [4 / 12](../624/EN.pdf) | [9](../624/build.log) | [97b26de9e74c](../624/SHA256SUMS) |
| [625](../../papers/625.md) | [3 / 9](../625/ZH.pdf) | [4 / 10](../625/EN.pdf) | [10](../625/build.log) | [9cebbf745460](../625/SHA256SUMS) |
| [626](../../papers/626.md) | [3 / 19](../626/ZH.pdf) | [4 / 20](../626/EN.pdf) | [7](../626/build.log) | [9e2ef6b94ff0](../626/SHA256SUMS) |
| [627](../../papers/627.md) | [3 / 15](../627/ZH.pdf) | [4 / 16](../627/EN.pdf) | [10](../627/build.log) | [9ea7ab61e677](../627/SHA256SUMS) |
| [628](../../papers/628.md) | [3 / 12](../628/ZH.pdf) | [4 / 13](../628/EN.pdf) | [9](../628/build.log) | [a2cb585c07a5](../628/SHA256SUMS) |
| [629](../../papers/629.md) | [3 / 9](../629/ZH.pdf) | [4 / 10](../629/EN.pdf) | [7](../629/build.log) | [448f15a1f970](../629/SHA256SUMS) |
| [630](../../papers/630.md) | [3 / 12](../630/ZH.pdf) | [4 / 13](../630/EN.pdf) | [9](../630/build.log) | [6b5656988437](../630/SHA256SUMS) |
| [631](../../papers/631.md) | [3 / 21](../631/ZH.pdf) | [4 / 22](../631/EN.pdf) | [8](../631/build.log) | [7978946c8407](../631/SHA256SUMS) |
| [632](../../papers/632.md) | [3 / 17](../632/ZH.pdf) | [3 / 17](../632/EN.pdf) | [8](../632/build.log) | [6cb8014e9c6e](../632/SHA256SUMS) |
| [633](../../papers/633.md) | [3 / 14](../633/ZH.pdf) | [4 / 15](../633/EN.pdf) | [8](../633/build.log) | [66b22ba9e617](../633/SHA256SUMS) |
| [634](../../papers/634.md) | [3 / 17](../634/ZH.pdf) | [3 / 17](../634/EN.pdf) | [9](../634/build.log) | [09b185cc97ac](../634/SHA256SUMS) |
| [635](../../papers/635.md) | [3 / 9](../635/ZH.pdf) | [4 / 10](../635/EN.pdf) | [10](../635/build.log) | [de7faadf9fac](../635/SHA256SUMS) |
| [636](../../papers/636.md) | [3 / 14](../636/ZH.pdf) | [3 / 14](../636/EN.pdf) | [9](../636/build.log) | [d17e82e13839](../636/SHA256SUMS) |
| [637](../../papers/637.md) | [3 / 15](../637/ZH.pdf) | [4 / 16](../637/EN.pdf) | [8](../637/build.log) | [1687259c9c77](../637/SHA256SUMS) |
| [638](../../papers/638.md) | [4 / 12](../638/ZH.pdf) | [5 / 13](../638/EN.pdf) | [12](../638/build.log) | [c119a3c3b7dd](../638/SHA256SUMS) |
| [639](../../papers/639.md) | [3 / 14](../639/ZH.pdf) | [4 / 15](../639/EN.pdf) | [11](../639/build.log) | [5e7e5dcb0e2a](../639/SHA256SUMS) |
| [640](../../papers/640.md) | [5 / 20](../640/ZH.pdf) | [6 / 21](../640/EN.pdf) | [13](../640/build.log) | [9bb338fcd83d](../640/SHA256SUMS) |
| 合计 / Total | 66 / 328 | 84 / 346 | 180 | |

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
