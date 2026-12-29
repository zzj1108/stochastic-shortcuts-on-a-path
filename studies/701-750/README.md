# 57度摩尔图中的彼得森计数 · Studies 701–750

Zijia Zhang · 2026-12-29 · ChatGPT 协助研究与写作 · AI-assisted working papers · 未经同行评审

[项目首页](../../README.md) · [第750篇](../../papers/750.md) · [中文合订本](Moore-701-750-ZH.pdf) · [English volume](Moore-701-750-EN.pdf) · [完整复现包](Moore-701-750-Verified.zip) · [SHA-256](SHA256SUMS)

## 本批结论

先读第750篇。以参数 (3250,57,0,1) 的假设简单图为前提。按诱导顶点集计彼得森副本数 P。每条非边有一张表，e 为3080个分离运输中的偶置换数，T 为分解出的二循环总数，修正为 T 减 e。d 计非零修正，m 计奇修正。b 计 e 偏离1540的表，B 计 e 为奇的表。用 H 表示奇表图，D 表示原图邻接乘 H 后在原图边上的模二读数。

| 条件 | 第700篇 | 第750篇 |
|---|---|---|
| 全部分支 | 30P+d ≥ b ≥ 822 | 30P+d ≥ b ≥ 872 |
| B = 0 | b ≥ 2058，5P+2d ≥ 2084 | b ≥ 2224，5P+2d ≥ 2154，30P+2d ≥ 4448+m |
| B > 0 | 30P+m ≥ B ≥ 822 | 30P+m ≥ B ≥ 872 |
| B > 0 且 D 为零 | P+m ≥ 116 | P+m ≥ 126，B ≥ 1858 |
| d = 0 | P ≥ 116，全偶时 P ≥ 417 | P ≥ 126，全偶时 P ≥ 431 |

若 P 为零，则 m 至少872，或 m 为零且 d 至少2224。这两类分布尚未排除。因而无条件的彼得森副本正下界和57度摩尔图的存在性仍待解决。

## Results and reading order

Read Study 750 first. The host is hypothetical. P counts induced Petersen vertex sets. At each nonedge the correction subtracts the number of even transports from the total number of transpositions. The symbols d and m count nonzero and odd corrections. There are B tables with an odd number of even transports. The combined inequality is 30P+d ≥ 872. When d vanishes the bound is P ≥ 126, rising to 431 when B also vanishes. Neither unconditional positivity nor existence of the host follows.

| 分部 | 读法 | Proof route |
|---|---|---|
| I · 701–710 | 矩形消去，低重量图的覆盖机制 | Rectangular annihilation and the small-cover argument |
| II · 711–720 | 外部行的附加代价，推导872 | Closed neighbourhoods and exclusion through 870 |
| III · 721–730 | 零方向的投影与支撑分段，推导1858 | Projections and the three support intervals |
| IV · 731–740 | 保留中心例外，按端点规模逐个排除 | Truncation, covariance and the 2224-size certificate |
| V · 741–750 | 有序删除和中心容量，两条计数汇合 | Ordered peeling, centre capacity and final bounds |

## 形式化范围 · Formal scope

[Series.lean](Series.lean) · [联合编译记录](Series.log) · [逐篇记录及哈希](verification.json) · [全量重放日志](replay_all.log)

逐篇源码有 98 条 theorem 声明，包含辅助引理。联合文件复用50篇中的代码。第739篇的核内枚举覆盖 s 从零至2223，第742篇覆盖零至1076。每篇有明确的核验范围。正文中的图论归约和前序引用仍需独立审读。

- **Bridge.Table** records the local ledger. The aggregate identities hold on lists of such entries.
- **S720.EitherCase** encodes two alternatives arising from the graph argument for small positive odd support. The kernel checks the ensuing contradiction.
- **Bridge.EvenData** assumes the excess inequality from the 600-vertex cover, the peeling constraints, the rank comparison and the aggregate price. Lean applies the finite certificates and eliminates these parameters.
- **Bridge.ZeroData** takes the moment, support, cover and incidence constraints as inputs when directions vanish. The linked theorem applies interval certificates and the three copy-count cases.
- **Bridge.Inputs** includes double counting, parity and the hypotheses that produce those interfaces. **Bridge.finalBound** is conditional on these inputs. Deriving them all from a Moore graph definition remains outside the checked proof.

These are linked working papers, including short lemmas and computations. They have not been peer reviewed. The number of declarations counts neither independent discoveries nor fully formalised graph theorems. No priority claim is made.

## 复现 · Reproduction

解压完整复现包，在该目录中执行以下命令。Lean 4.19.0 使用 Std。重建页面使用 Python 3.12、PyMuPDF 1.26.6 与 Pillow 13.0.0。

```sh
PAGES=1 sh replay_all.sh
python bind_volumes.py
```

The first command checks the manifest, recompiles Series.lean, extracts each proof.zip in a fresh directory, reruns its calculations and compares the delivered PDFs and page hashes. Omit PAGES=1 to skip rendering. The second command makes navigable collected volumes and rechecks every imported page. Each individual proof.zip also works on its own via sh replay.sh. The four page counts per item are Chinese body and total, then English body and total. Rendering depends on the stated environment.

## 前序依据 · Earlier studies

本次重放只覆盖第701至750篇。前序工作稿按下列固定版本查阅。 Earlier papers are referenced at this pinned revision.

[443](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/99c83b6ef7a36b3ccd0d887bd65c1c36ef814887/papers/443.md) · [621](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/99c83b6ef7a36b3ccd0d887bd65c1c36ef814887/papers/621.md) · [638](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/99c83b6ef7a36b3ccd0d887bd65c1c36ef814887/papers/638.md) · [639](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/99c83b6ef7a36b3ccd0d887bd65c1c36ef814887/papers/639.md) · [647](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/99c83b6ef7a36b3ccd0d887bd65c1c36ef814887/papers/647.md) · [648](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/99c83b6ef7a36b3ccd0d887bd65c1c36ef814887/papers/648.md) · [650](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/99c83b6ef7a36b3ccd0d887bd65c1c36ef814887/papers/650.md) · [651](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/99c83b6ef7a36b3ccd0d887bd65c1c36ef814887/papers/651.md) · [655](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/99c83b6ef7a36b3ccd0d887bd65c1c36ef814887/papers/655.md) · [656](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/99c83b6ef7a36b3ccd0d887bd65c1c36ef814887/papers/656.md) · [660](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/99c83b6ef7a36b3ccd0d887bd65c1c36ef814887/papers/660.md) · [661](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/99c83b6ef7a36b3ccd0d887bd65c1c36ef814887/papers/661.md) · [663](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/99c83b6ef7a36b3ccd0d887bd65c1c36ef814887/papers/663.md) · [665](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/99c83b6ef7a36b3ccd0d887bd65c1c36ef814887/papers/665.md) · [666](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/99c83b6ef7a36b3ccd0d887bd65c1c36ef814887/papers/666.md) · [671](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/99c83b6ef7a36b3ccd0d887bd65c1c36ef814887/papers/671.md) · [672](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/99c83b6ef7a36b3ccd0d887bd65c1c36ef814887/papers/672.md) · [679](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/99c83b6ef7a36b3ccd0d887bd65c1c36ef814887/papers/679.md) · [680](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/99c83b6ef7a36b3ccd0d887bd65c1c36ef814887/papers/680.md) · [681](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/99c83b6ef7a36b3ccd0d887bd65c1c36ef814887/papers/681.md) · [683](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/99c83b6ef7a36b3ccd0d887bd65c1c36ef814887/papers/683.md) · [684](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/99c83b6ef7a36b3ccd0d887bd65c1c36ef814887/papers/684.md) · [685](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/99c83b6ef7a36b3ccd0d887bd65c1c36ef814887/papers/685.md) · [686](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/99c83b6ef7a36b3ccd0d887bd65c1c36ef814887/papers/686.md) · [687](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/99c83b6ef7a36b3ccd0d887bd65c1c36ef814887/papers/687.md) · [688](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/99c83b6ef7a36b3ccd0d887bd65c1c36ef814887/papers/688.md) · [689](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/99c83b6ef7a36b3ccd0d887bd65c1c36ef814887/papers/689.md) · [690](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/99c83b6ef7a36b3ccd0d887bd65c1c36ef814887/papers/690.md) · [691](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/99c83b6ef7a36b3ccd0d887bd65c1c36ef814887/papers/691.md) · [694](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/99c83b6ef7a36b3ccd0d887bd65c1c36ef814887/papers/694.md) · [696](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/99c83b6ef7a36b3ccd0d887bd65c1c36ef814887/papers/696.md) · [697](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/99c83b6ef7a36b3ccd0d887bd65c1c36ef814887/papers/697.md) · [698](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/99c83b6ef7a36b3ccd0d887bd65c1c36ef814887/papers/698.md) · [699](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/99c83b6ef7a36b3ccd0d887bd65c1c36ef814887/papers/699.md) · [700](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/99c83b6ef7a36b3ccd0d887bd65c1c36ef814887/papers/700.md)

## 分篇目录 · Individual papers

## I　矩形消去与小覆盖 · I   Rectangular annihilation and small covers

### 701　边两端到半距的乘积与稀疏覆盖

**Endpoint deficits from half distance and a sparse cover**

矩形消去图中，若边数的四倍小于核距离参数的平方，所有度数严格超过半距的点组成一个顶点覆盖。还可逐边保留两端的度数缺口。

In a rectangular annihilation problem, vertices of degree strictly above half distance cover every edge when four times the edge count is below the squared distance parameter. A product retains the individual degree deficits.

Lean 用整数恒等式核验局部预算向覆盖判据的转换。矩形的列交条件用于正文的预算推导。

Lean checks the integer conversion from a local budget to a cover. Column intersections enter the derivation in the text.

[中文稿](../701/ZH.md) · [English](../701/EN.md) · [中文 PDF](../701/ZH.pdf) · [English PDF](../701/EN.pdf) · [Lean](../701/P701.lean) · [Build](../701/build.log) · [Checks](../701/check.log) · [Pages](../701/visual.log) · [Replay](../701/proof.zip) · [SHA256](../701/SHA256SUMS)

### 702　覆盖外列的核字延拓与唯一性

**Unique kernel extensions across a cover**

只要覆盖大小 w 小于 g，覆盖外的每个交叉列就唯一地延拓为全坐标核字。该结论同时控制主块中的重叠。

For any cover of size w below g, each crossing column outside the cover has a unique extension to a full kernel word. The extension also controls overlaps in the principal block.

Lean 从有限布尔坐标验证延拓的相消律和短支撑唯一性推论。

Lean checks binary coordinate cancellation and the short-support uniqueness implication.

[中文稿](../702/ZH.md) · [English](../702/EN.md) · [中文 PDF](../702/ZH.pdf) · [English PDF](../702/EN.pdf) · [Lean](../702/P702.lean) · [Build](../702/build.log) · [Checks](../702/check.log) · [Pages](../702/visual.log) · [Replay](../702/proof.zip) · [SHA256](../702/SHA256SUMS)

### 703　重顶点不能只在覆盖内部连边

**Why a heavy vertex needs a crossing edge**

在严格稀疏区间，度数超过半距的每个顶点都必须接触低度点。证明使用独占行的全部相消成本。

Under strict sparsity every vertex above half distance must meet a low vertex. The proof charges every cancellation at its private rows.

Lean 验证总度的两个不交来源及相消带来的矛盾。

Lean checks the two disjoint degree budgets and the cancellation contradiction.

[中文稿](../703/ZH.md) · [English](../703/EN.md) · [中文 PDF](../703/ZH.pdf) · [English PDF](../703/EN.pdf) · [Lean](../703/P703.lean) · [Build](../703/build.log) · [Checks](../703/check.log) · [Pages](../703/visual.log) · [Replay](../703/proof.zip) · [SHA256](../703/SHA256SUMS)

### 704　小于四分之一平方的覆盖定理

**The cover theorem below a quarter square**

若四倍边数小于距离参数的平方，则高于半距的顶点不足半距。它们覆盖所有边，且覆盖的每个成员在外部至少有 g 减 w 个邻点。

Below the quarter-square threshold the vertices above half distance number less than half distance. They cover all edges and each has at least g minus w neighbours outside the cover.

Lean 证明带交叉预算的半距排除和乘积结论。

Lean proves the half-distance exclusion and product bound from crossing budgets.

[中文稿](../704/ZH.md) · [English](../704/EN.md) · [中文 PDF](../704/ZH.pdf) · [English PDF](../704/EN.pdf) · [Lean](../704/P704.lean) · [Build](../704/build.log) · [Checks](../704/check.log) · [Pages](../704/visual.log) · [Replay](../704/proof.zip) · [SHA256](../704/SHA256SUMS)

### 705　一次确定的最小覆盖和匹配

**A canonical minimum cover and matching**

严格稀疏时，重顶点集是唯一最小覆盖，最大匹配数等于其大小，即使重顶点之间仍有边。

Under strict sparsity the heavy set is the unique minimum cover and its size equals the matching number, even if heavy vertices interact.

Lean 通过列表递归构造不同代表，并核验较小覆盖不能漏掉一行。

Lean constructs distinct representatives by list recursion and checks exclusion of an omitted row.

[中文稿](../705/ZH.md) · [English](../705/EN.md) · [中文 PDF](../705/ZH.pdf) · [English PDF](../705/EN.pdf) · [Lean](../705/P705.lean) · [Build](../705/build.log) · [Checks](../705/check.log) · [Pages](../705/visual.log) · [Replay](../705/proof.zip) · [SHA256](../705/SHA256SUMS)

### 706　覆盖乘积式的等号与稳定余量

**Equality and stability in the cover product**

超出覆盖乘积的边数精确分成三项。由此得到等号分类，以及短支撑下的完整行重合判据。

The surplus over the cover product splits into three exact terms. This yields equality classification and a coincidence test for intact rows on short supports.

Lean 核验逐行分解、总量传递及完整行的距离估计。

Lean checks per-row splitting, summation and the repetition estimate.

[中文稿](../706/ZH.md) · [English](../706/EN.md) · [中文 PDF](../706/ZH.pdf) · [English PDF](../706/EN.pdf) · [Lean](../706/P706.lean) · [Build](../706/build.log) · [Checks](../706/check.log) · [Pages](../706/visual.log) · [Replay](../706/proof.zip) · [SHA256](../706/SHA256SUMS)

### 707　极小覆盖在偶度约束下的价格

**Pricing minimal covers under even degrees**

任意小于距离的极小覆盖都满足乘积界。距离与覆盖大小之差为奇数时，偶度条件迫使额外的半覆盖费用。

Any inclusion-minimal cover smaller than the distance satisfies the product bound. An odd distance gap and even degrees force an extra half-cover cost.

Lean 核验奇交叉基准给出的逐点与总量不等式。

Lean checks the local and aggregate odd-gap inequalities.

[中文稿](../707/ZH.md) · [English](../707/EN.md) · [中文 PDF](../707/ZH.pdf) · [English PDF](../707/EN.pdf) · [Lean](../707/P707.lean) · [Build](../707/build.log) · [Checks](../707/check.log) · [Pages](../707/visual.log) · [Replay](../707/proof.zip) · [SHA256](../707/SHA256SUMS)

### 708　有限列集上的核字与内部度

**Kernel words and internal degrees on a Moore graph**

在57度摩尔图上，重量58的邻接核字支撑独立。任意更重核字的重量余量控制其诱导最大度及三重以上的外部接触。

A weight-58 adjacency kernel word on a Moore graph of degree 57 is independent. Extra weight bounds its induced maximum degree and higher exterior contacts.

Lean 核验分层计数和两次求和后的余量恒等式。

Lean checks the layer count and aggregated surplus identity.

[中文稿](../708/ZH.md) · [English](../708/EN.md) · [中文 PDF](../708/ZH.pdf) · [English PDF](../708/EN.pdf) · [Lean](../708/P708.lean) · [Build](../708/build.log) · [Checks](../708/check.log) · [Pages](../708/visual.log) · [Replay](../708/proof.zip) · [SHA256](../708/SHA256SUMS)

### 709　方向边只能使用有缺损的交叉列

**Direction edges can spend only defective columns**

当奇表图 H 有一个小于58点的极小覆盖时，覆盖外方向图的度数和至多为覆盖乘积余量乘以59减覆盖大小的差。

For a minimal odd-table cover of size below 58 the exterior direction degree sum is at most the product surplus times 59 minus the cover size.

Lean 证明完整列排斥和逐列费用的列表汇总。

Lean checks exclusion for intact columns and sums the column charges.

[中文稿](../709/ZH.md) · [English](../709/EN.md) · [中文 PDF](../709/ZH.pdf) · [English PDF](../709/EN.pdf) · [Lean](../709/P709.lean) · [Build](../709/build.log) · [Checks](../709/check.log) · [Pages](../709/visual.log) · [Replay](../709/proof.zip) · [SHA256](../709/SHA256SUMS)

### 710　从小覆盖到奇表的直接排除区间

**A direct exclusion interval from small covers**

在假设的57度摩尔图中，若奇表数为正且至多854，则每个顶点覆盖至少有30个点。作为无覆盖假设的推论，正奇表数至少842。

In a hypothetical Moore graph of degree 57, a positive odd-table count at most 854 requires every cover to have at least 30 vertices. Without a cover hypothesis the positive count is at least 842.

Lean 核验三个覆盖区间的算术、半距取整和总边数进位。

Lean checks three cover ranges, half-distance rounding and the total parity step.

[中文稿](../710/ZH.md) · [English](../710/EN.md) · [中文 PDF](../710/ZH.pdf) · [English PDF](../710/EN.pdf) · [Lean](../710/P710.lean) · [Build](../710/build.log) · [Checks](../710/check.log) · [Pages](../710/visual.log) · [Replay](../710/proof.zip) · [SHA256](../710/SHA256SUMS)

## II　奇表的自适应覆盖 · II   Adaptive covers of odd tables

### 711　闭邻域奇性与外部二步路的余量

**Closed-neighbourhood parity and exterior two-step slack**

在度 r 的直径二摩尔图中，t 个闭邻域的对称差至少含 t 乘 r 加一减 t 的积那么多点。只计所选点外面的奇邻点也有这个下界。

In a diameter-two Moore graph of degree r the symmetric difference of t closed neighbourhoods has size at least t times r plus one minus t. Even the exterior odd neighbours alone satisfy the bound.

Lean 核验奇数指示的整数估计与内外矩消元。

Lean checks the odd-indicator estimate and elimination of interior and exterior moments.

[中文稿](../711/ZH.md) · [English](../711/EN.md) · [中文 PDF](../711/ZH.pdf) · [English PDF](../711/EN.pdf) · [Lean](../711/P711.lean) · [Build](../711/build.log) · [Checks](../711/check.log) · [Pages](../711/visual.log) · [Replay](../711/proof.zip) · [SHA256](../711/SHA256SUMS)

### 712　支撑外的一行如何分解成闭邻域

**Decomposing an exterior row into closed neighbourhoods**

方向图对称时，支撑外任意行的 AH 由一组互不重复的方向终点的闭邻域异或给出。方向终点数可以直接相加。

With symmetric directions every exterior row of AH is an exclusive sum of closed neighbourhoods of distinct direction endpoints. The endpoint count adds without cancellation.

Lean 核验二元行等式与列表上的奇偶提取。

Lean checks the binary row identity and extraction of parity on lists.

[中文稿](../712/ZH.md) · [English](../712/EN.md) · [中文 PDF](../712/ZH.pdf) · [English PDF](../712/EN.pdf) · [Lean](../712/P712.lean) · [Build](../712/build.log) · [Checks](../712/check.log) · [Pages](../712/visual.log) · [Replay](../712/proof.zip) · [SHA256](../712/SHA256SUMS)

### 713　每次外部非零命中的额外成本

**An extra cost for each nonzero exterior hit**

若活动根 x 的奇表度 k 不超过28，外部邻点 z 的 AH 行非零，则 z 的邻点奇表度之和至少58加 k 减根的方向度。

For an active root x of odd-table degree k at most 28, any exterior neighbour z with nonzero AH row has neighbour degree sum at least 58 plus k minus the root direction degree.

Lean 从闭邻域下界和根的度数差证明局部门槛。

Lean derives the threshold from the closed bound and the root deficit.

[中文稿](../713/ZH.md) · [English](../713/EN.md) · [中文 PDF](../713/ZH.pdf) · [English PDF](../713/EN.pdf) · [Lean](../713/P713.lean) · [Build](../713/build.log) · [Checks](../713/check.log) · [Pages](../713/visual.log) · [Replay](../713/proof.zip) · [SHA256](../713/SHA256SUMS)

### 714　带原图邻点扣款的逐边预算

**An edge budget reserving host neighbours**

把外部行附加费与不能参与任何读数的原图邻点合并，得到奇表边的四参数下界。

An edge of the odd-table graph obeys a four-parameter bound combining exterior charges with neighbours unavailable to the readings.

Lean 验证扣除根的常数项及从逐类求和到强化式的转化。

Lean verifies root subtraction and the arithmetic transition from grouped costs.

[中文稿](../714/ZH.md) · [English](../714/EN.md) · [中文 PDF](../714/ZH.pdf) · [English PDF](../714/EN.pdf) · [Lean](../714/P714.lean) · [Build](../714/build.log) · [Checks](../714/check.log) · [Pages](../714/visual.log) · [Replay](../714/proof.zip) · [SHA256](../714/SHA256SUMS)

### 715　双轻端点的最低费用和等号分类

**Minimum cost and equality for two light endpoints**

若奇表边两端的度数至多28，方向对称，则奇表数至少870。等号要求两端各有恰好等于自身奇表度的内部邻点，且这些邻点都只有两条奇表边。

An odd edge with both degrees at most 28 costs at least 870 odd tables under symmetric directions. Equality requires each end to have as many internal neighbours as its odd degree, each such neighbour of odd-table degree two.

Lean 验证邻点数的整数最小值及等号约束。

Lean checks the integer minimum and its equality constraints.

[中文稿](../715/ZH.md) · [English](../715/EN.md) · [中文 PDF](../715/ZH.pdf) · [English PDF](../715/EN.pdf) · [Lean](../715/P715.lean) · [Build](../715/build.log) · [Checks](../715/check.log) · [Pages](../715/visual.log) · [Replay](../715/proof.zip) · [SHA256](../715/SHA256SUMS)

### 716　用中心角排除双轻边临界等号

**An angular obstruction to equality for a light edge**

奇表数不超过870时，不存在两端度数都在28以内的奇表边。更一般地，只要根的方向度为正，它的邻点费用就不能按每人两次取等。

With at most 870 odd tables no odd edge has both degrees at most 28. More generally a root with positive direction degree cannot attain the two-per-neighbour price.

Lean 核验中心相邻对的度数余量和双轻边排除。

Lean checks the surplus from a centred pair and light-edge exclusion.

[中文稿](../716/ZH.md) · [English](../716/EN.md) · [中文 PDF](../716/ZH.pdf) · [English PDF](../716/EN.pdf) · [Lean](../716/P716.lean) · [Build](../716/build.log) · [Checks](../716/check.log) · [Pages](../716/visual.log) · [Replay](../716/proof.zip) · [SHA256](../716/SHA256SUMS)

### 717　大度覆盖的压缩与端点冗余

**Compressing a heavy cover and removing redundancy**

若至少一张奇表且总数至多870，度数至少30的顶点中存在一个大小至多29的覆盖。论证在压缩前不需要所有重顶点都有外邻点。

With a positive count of at most 870 odd tables, vertices of degree at least 30 contain a cover of size at most 29. Compression does not assume that every heavy vertex initially has an outside neighbour.

Lean 检查覆盖大小的凹二次式、临界度数与内部空图矛盾。

Lean checks the concave quadratic, boundary degrees and the empty-interior contradiction.

[中文稿](../717/ZH.md) · [English](../717/EN.md) · [中文 PDF](../717/ZH.pdf) · [English PDF](../717/EN.pdf) · [Lean](../717/P717.lean) · [Build](../717/build.log) · [Checks](../717/check.log) · [Pages](../717/visual.log) · [Replay](../717/proof.zip) · [SHA256](../717/SHA256SUMS)

### 718　利用核字的奇偶性削减方向预算

**Kernel parity cuts the direction budget**

覆盖余量控制外部方向图总度的系数可以从 g 加一减到 g 的一半加一，其中 g 是58减覆盖大小，假定 g 至少二。

The multiplier on cover surplus for exterior direction degree falls from g plus one to half g plus one, where g is 58 minus the cover size and at least two.

Lean 核验两种缺损在同一斜率下的上界及其线性合并。

Lean checks the common slope for two types of defect and its linear aggregation.

[中文稿](../718/ZH.md) · [English](../718/EN.md) · [中文 PDF](../718/ZH.pdf) · [English PDF](../718/EN.pdf) · [Lean](../718/P718.lean) · [Build](../718/build.log) · [Checks](../718/check.log) · [Pages](../718/visual.log) · [Replay](../718/proof.zip) · [SHA256](../718/SHA256SUMS)

### 719　跨越四个覆盖规模的方向图消失判据

**A direction-vanishing test across four cover sizes**

若存在至多29点的极小覆盖且奇表至多870，覆盖外的方向图必空。在二十六点与二十七点之间需要切换估计。

With a minimal cover through size 29 and at most 870 odd tables the exterior direction graph vanishes. The effective estimate changes between sizes 26 and 27.

Lean 证明极小度全扫描与覆盖余量的组合。

Lean checks all minimum degrees and combines the cover surplus constraints.

[中文稿](../719/ZH.md) · [English](../719/EN.md) · [中文 PDF](../719/ZH.pdf) · [English PDF](../719/EN.pdf) · [Lean](../719/P719.lean) · [Build](../719/build.log) · [Checks](../719/check.log) · [Pages](../719/visual.log) · [Replay](../719/proof.zip) · [SHA256](../719/SHA256SUMS)

### 720　正奇表数的872界及非零方向分支

**The 872 bound for positive odd support**

在假设的57度直径二摩尔图上，若偶运输数为奇数的表非空，则至少有872张。该结论不要求交换修正为零，也不要求事先知道方向图是否为空。

In a hypothetical degree-57 diameter-two Moore graph, a nonempty set of tables with odd even-transport count has size at least 872. This requires neither vanishing corrections nor prior knowledge of the direction graph.

Lean 组合轻边、重覆盖及外部方向的排除接口。主包还将这些接口与前篇的数值推导连接。

Lean combines exclusion interfaces for light edges, heavy covers and exterior directions. The collected proof links these to earlier quantitative arguments.

[中文稿](../720/ZH.md) · [English](../720/EN.md) · [中文 PDF](../720/ZH.pdf) · [English PDF](../720/EN.pdf) · [Lean](../720/P720.lean) · [Build](../720/build.log) · [Checks](../720/check.log) · [Pages](../720/visual.log) · [Replay](../720/proof.zip) · [SHA256](../720/SHA256SUMS)

## III　零方向支撑与列重 · III   Supports and weights with zero directions

### 721　零方向的小覆盖为何要付两次投影费用

**Two projections behind the price of a zero-direction cover**

奇表非空且方向全零时，若极小覆盖大小 w 至多57，奇表数 B 至少为 w 乘112减 w 的积。

For nonempty odd support with zero directions, a minimal cover of size w through 57 forces B at least w times the difference of 112 and w.

Lean 核验允许的全部偶重量与投影转回交叉块时的损耗。

Lean checks the even weights and the cost of restricting the projection back to crossings.

[中文稿](../721/ZH.md) · [English](../721/EN.md) · [中文 PDF](../721/ZH.pdf) · [English PDF](../721/EN.pdf) · [Lean](../721/P721.lean) · [Build](../721/build.log) · [Checks](../721/check.log) · [Pages](../721/visual.log) · [Replay](../721/proof.zip) · [SHA256](../721/SHA256SUMS)

### 722　覆盖的加权阈值与可选子集

**Weighted cover thresholds and selectable subsets**

当方向全零且奇表数在一至2459之间，每个顶点覆盖至少有58点。尤其存在58个点的奇表度加内部原图度至少58。

For zero directions and between one and 2459 odd tables every cover has at least 58 vertices. In particular 58 vertices have odd degree plus internal host degree at least 58.

Lean 核验覆盖禁区与交换两端的逻辑。

Lean verifies the forbidden cover range and reversal of endpoints.

[中文稿](../722/ZH.md) · [English](../722/EN.md) · [中文 PDF](../722/ZH.pdf) · [English PDF](../722/EN.pdf) · [Lean](../722/P722.lean) · [Build](../722/build.log) · [Checks](../722/check.log) · [Pages](../722/visual.log) · [Replay](../722/proof.zip) · [SHA256](../722/SHA256SUMS)

### 723　只使用五十八个点的整数矩界

**An integer moment bound on just 58 vertices**

零方向时若奇表非空，则至少1350张。仅需取一个覆盖中的58点，不需知道最小覆盖本身的结构。

With zero directions a nonempty odd-table graph has at least 1350 edges. Only 58 points of a cover are needed, without knowing the structure of a minimum cover.

Lean 证明一般整数切线及选定斜率下的消元。

Lean proves the discrete tangent bound and eliminates the chosen slope.

[中文稿](../723/ZH.md) · [English](../723/EN.md) · [中文 PDF](../723/ZH.pdf) · [English PDF](../723/EN.pdf) · [Lean](../723/P723.lean) · [Build](../723/build.log) · [Checks](../723/check.log) · [Pages](../723/visual.log) · [Replay](../723/proof.zip) · [SHA256](../723/SHA256SUMS)

### 724　每个活动列的投影需求与总度供给

**Column demand and total degree supply**

方向全零时，各点的列重代价 k 乘58减 k 的正部之和至多为 k 与内部原图度的乘积和。

With zero directions the sum of k times the positive part of 58 minus k is bounded by the sum of k times internal host degree.

Lean 检查正部截断与列表求和的单调性。

Lean checks truncation and monotonicity of list summation.

[中文稿](../724/ZH.md) · [English](../724/EN.md) · [中文 PDF](../724/ZH.pdf) · [English PDF](../724/EN.pdf) · [Lean](../724/P724.lean) · [Build](../724/build.log) · [Checks](../724/check.log) · [Pages](../724/visual.log) · [Replay](../724/proof.zip) · [SHA256](../724/SHA256SUMS)

### 725　两个计价函数与最小公共斜率

**Two local prices and a minimal common slope**

将投影需求与高和覆盖联合计价，可用斜率59的两个线性函数控制全部局部项。对未选点的指定截距，整数斜率58不够。

Combining projection demand with the high-sum cover gives two linear prices of slope 59. For the prescribed intercept outside the selection, integer slope 58 fails.

Lean 证明适用于无上界偶度的两式，单独处理高于58的尾部。

Lean proves both inequalities without an upper bound on even degree, separating the tail above 58.

[中文稿](../725/ZH.md) · [English](../725/EN.md) · [中文 PDF](../725/ZH.pdf) · [English PDF](../725/EN.pdf) · [Lean](../725/P725.lean) · [Build](../725/build.log) · [Checks](../725/check.log) · [Pages](../725/visual.log) · [Replay](../725/proof.zip) · [SHA256](../725/SHA256SUMS)

### 726　大支撑的线性证书与谱修正

**A linear certificate and spectral correction on large supports**

方向为零且活动点至少760个时，奇表数至少1858。估计同时使用58点的局部接触上限和整个支撑的内部边数。

With zero directions and at least 760 active vertices, there are at least 1858 odd tables. This uses both a local contact cap on 58 points and the internal edges of the entire support.

Lean 检验两个矩界和局部价格总和的整数矛盾。

Lean checks the integer contradiction from the two moments and aggregate prices.

[中文稿](../726/ZH.md) · [English](../726/EN.md) · [中文 PDF](../726/ZH.pdf) · [English PDF](../726/EN.pdf) · [Lean](../726/P726.lean) · [Build](../726/build.log) · [Checks](../726/check.log) · [Pages](../726/visual.log) · [Replay](../726/proof.zip) · [SHA256](../726/SHA256SUMS)

### 727　把低度外点的两端费用分开

**Charging both ends of a light exterior incidence**

令 W 为内部度至少58减 a 的活动点。若 W 外所有奇表度超过 a 的点都达到 K，则在零方向、小于2460张奇表的非空分支，二倍 B 至少为 K 乘58减 w 再加四倍 u 减58的差，其中 K 至少四且 w 不超过58。

Let W contain active vertices of internal degree at least 58 minus a. Suppose odd degrees above a outside W reach K. For nonempty zero-direction support below 2460 tables, twice B is at least K times the gap from w to 58 plus four times the excess of u over 58, for K at least four and w at most 58.

Lean 验证三个不交点集的费用合成。

Lean verifies aggregation on three disjoint sets.

[中文稿](../727/ZH.md) · [English](../727/EN.md) · [中文 PDF](../727/ZH.pdf) · [English PDF](../727/EN.pdf) · [Lean](../727/P727.lean) · [Build](../727/build.log) · [Checks](../727/check.log) · [Pages](../727/visual.log) · [Replay](../727/proof.zip) · [SHA256](../727/SHA256SUMS)

### 728　中段支撑的列重禁区与整数证书

**Forbidden weights and integer certificates for intermediate supports**

方向为零且活动集大小在260至759之间时，奇表数至少1858。证书用列重禁区两侧的端点，避免逐图搜索。

With zero directions and support size 260 through 759, there are at least 1858 odd tables. The certificate uses endpoints of forbidden weight intervals to avoid searching hosts.

Lean 逐一检查500个支撑数上的间隔端点、邻域并及费用下界。

Lean checks gap endpoints, neighbourhood union and pricing for all 500 sizes.

[中文稿](../728/ZH.md) · [English](../728/EN.md) · [中文 PDF](../728/ZH.pdf) · [English PDF](../728/EN.pdf) · [Lean](../728/P728.lean) · [Build](../728/build.log) · [Checks](../728/check.log) · [Pages](../728/visual.log) · [Replay](../728/proof.zip) · [SHA256](../728/SHA256SUMS)

### 729　短支撑上的两列森林与高重量密度

**Two low-degree forest vertices force dense short supports**

方向为零时，若活动集不足260点且非空，则至少有2842张奇表。这里直接计奇表关联，无需假设修正全零。

With zero directions, nonempty support below 260 forces at least 2842 odd tables. We count odd-table incidences directly without requiring zero corrections.

Lean 检查两组邻点并的扣款和各区间度数预算。

Lean checks the two-neighbourhood deductions and the interval budgets.

[中文稿](../729/ZH.md) · [English](../729/EN.md) · [中文 PDF](../729/ZH.pdf) · [English PDF](../729/EN.pdf) · [Lean](../729/P729.lean) · [Build](../729/build.log) · [Checks](../729/check.log) · [Pages](../729/visual.log) · [Replay](../729/proof.zip) · [SHA256](../729/SHA256SUMS)

### 730　零方向分支的1858界与短支撑排除

**The 1858 bound with zero directions and exclusion of short support**

非空奇表图若方向为零，至少有1858条边。若只知道修正为奇的表至多四张，也能在有奇表时使用这一下界。

A nonempty odd-table graph with zero directions has at least 1858 edges. With at most four odd corrections this also applies whenever there are odd tables.

Lean 检查区间拼合、奇修正数与副本重数的独立约束。

Lean checks interval assembly and separate constraints on odd corrections and copy multiplicities.

[中文稿](../730/ZH.md) · [English](../730/EN.md) · [中文 PDF](../730/ZH.pdf) · [English PDF](../730/EN.pdf) · [Lean](../730/P730.lean) · [Build](../730/build.log) · [Checks](../730/check.log) · [Pages](../730/visual.log) · [Replay](../730/proof.zip) · [SHA256](../730/SHA256SUMS)

## IV　全偶分支的谱与边界 · IV   Spectra and boundaries in the even branch

### 731　非零流与截断损失的联合费用

**Joint cost of flow support and truncation**

对满足角图双向守恒的实权非边图，一个中心的额外流量位置与被截掉的度数可以共用四倍局部余量。

For real nonedge weights with bilateral angular conservation, excess flow positions and truncated degrees share four times the local slack at a centre.

Lean 检查是否发生截断的两种预算和联合不等式。

Lean checks both truncation cases and their joint bound.

[中文稿](../731/ZH.md) · [English](../731/EN.md) · [中文 PDF](../731/ZH.pdf) · [English PDF](../731/EN.pdf) · [Lean](../731/P731.lean) · [Build](../731/build.log) · [Checks](../731/check.log) · [Pages](../731/visual.log) · [Replay](../731/proof.zip) · [SHA256](../731/SHA256SUMS)

### 732　双向守恒下的四倍度数尾界

**A factor-four degree tail under bilateral conservation**

记非零实权非边数为 b，端点数为 s，各点普通度为 r。满足双向角图守恒时，超过四的度数总量至多为四倍边点差。第686篇的系数是六。

For b nonzero real nonedges on s endpoints with degrees r, bilateral angular conservation bounds total degree above four by four times the edge-vertex gap. Study 686 used six.

Lean 核验从中心计数切换到端点计数的标量合并。

Lean verifies scalar aggregation after switching from centres to endpoints.

[中文稿](../732/ZH.md) · [English](../732/EN.md) · [中文 PDF](../732/ZH.pdf) · [English PDF](../732/EN.pdf) · [Lean](../732/P732.lean) · [Build](../732/build.log) · [Checks](../732/check.log) · [Pages](../732/visual.log) · [Replay](../732/proof.zip) · [SHA256](../732/SHA256SUMS)

### 733　四倍系数的极值构造与适用限制

**Sharpness of the factor four under conservation alone**

在允许一般围长五宿主的守恒问题中，四倍系数已不可下降。达到等号的构造同时显示仅靠守恒不足以给出摩尔图上的最佳估计。

With general hosts of girth five allowed, the coefficient four cannot decrease under conservation alone. Equality constructions identify the limits of this relaxation for Moore graphs.

Lean 核验任意参数下的计数以及角图局部权重的守恒值。

Lean checks the parametrized counts and local conservation weights.

[中文稿](../733/ZH.md) · [English](../733/EN.md) · [中文 PDF](../733/ZH.pdf) · [English PDF](../733/EN.pdf) · [Lean](../733/P733.lean) · [Build](../733/build.log) · [Checks](../733/check.log) · [Pages](../733/visual.log) · [Replay](../733/proof.zip) · [SHA256](../733/SHA256SUMS)

### 734　保留逐点异常度的六百点覆盖

**A 600-vertex cover retaining individual departure degrees**

全偶分支中，对任意二至56的门槛 k，将异常度超过门槛的点、三项和至少57的点与坏方向中心合并，至少得到600个点。

In the even branch the union of vertices with departure degree above k, local sum at least 57 and deficient centres has size at least 600, for every threshold k from two through 56.

Lean 证明两端排斥及删除中心后可用邻点的门槛。

Lean checks endpoint exclusion and the residual neighbour threshold.

[中文稿](../734/ZH.md) · [English](../734/EN.md) · [中文 PDF](../734/ZH.pdf) · [English PDF](../734/EN.pdf) · [Lean](../734/P734.lean) · [Build](../734/build.log) · [Checks](../734/check.log) · [Pages](../734/visual.log) · [Replay](../734/proof.zip) · [SHA256](../734/SHA256SUMS)

### 735　两类邻接计数的精确协方差

**Exact covariance of two neighbour counts**

把第734篇的中心集同时作为第二个邻接目标，混合二次项可由中心门槛直接控制。

When the centres of Study 734 are the second target, their defining threshold bounds the mixed quadratic term.

Lean 核验中心化后的整系数恒等式与上界。

Lean checks the cleared identity and its upper estimate.

[中文稿](../735/ZH.md) · [English](../735/EN.md) · [中文 PDF](../735/ZH.pdf) · [English PDF](../735/EN.pdf) · [Lean](../735/P735.lean) · [Build](../735/build.log) · [Checks](../735/check.log) · [Pages](../735/visual.log) · [Replay](../735/proof.zip) · [SHA256](../735/SHA256SUMS)

### 736　从中心协方差到任意点集的总超额

**From centre covariance to aggregate excess on an arbitrary set**

对邻接和的超额采用任意集合上的质心估计，允许用一个显式整数替代未知的中心数。

An estimate for aggregate excess of the neighbour sum on any set permits an explicit integer replacement for the unknown number of centres.

Lean 核验方差相加及二次项单调的整数步骤。

Lean checks variance addition and the integer monotonicity step.

[中文稿](../736/ZH.md) · [English](../736/EN.md) · [中文 PDF](../736/ZH.pdf) · [English PDF](../736/EN.pdf) · [Lean](../736/P736.lean) · [Build](../736/build.log) · [Checks](../736/check.log) · [Pages](../736/visual.log) · [Replay](../736/proof.zip) · [SHA256](../736/SHA256SUMS)

### 737　中心例外与高次数点的联合扣除

**Joint deductions for centres and high degrees**

在六百点覆盖中优先纳入全部高次数点，可给其余点的邻接和建立与剩余人数成仿射关系的下界。

Prioritising all high-degree vertices in the 600-point cover gives an affine lower bound for the neighbour mass of the remainder.

Lean 检查两类逐点门槛及总扣除的消元。

Lean checks the two local thresholds and elimination of aggregate deductions.

[中文稿](../737/ZH.md) · [English](../737/EN.md) · [中文 PDF](../737/ZH.pdf) · [English PDF](../737/EN.pdf) · [Lean](../737/P737.lean) · [Build](../737/build.log) · [Checks](../737/check.log) · [Pages](../737/visual.log) · [Replay](../737/proof.zip) · [SHA256](../737/SHA256SUMS)

### 738　仿射下界与平方根界的一端判据

**A one-end test for an affine minorant against a square root**

只需检验最小轻点数处的斜率和间隙，就能同时排除所有可能的高点数。

Slope and separation at the minimum light count rule out all possible high counts at once.

Lean 证明平方比较及严格间隙沿整个区间传递。

Lean proves the squared comparison and propagation of strict separation.

[中文稿](../738/ZH.md) · [English](../738/EN.md) · [中文 PDF](../738/ZH.pdf) · [English PDF](../738/EN.pdf) · [Lean](../738/P738.lean) · [Build](../738/build.log) · [Checks](../738/check.log) · [Pages](../738/visual.log) · [Replay](../738/proof.zip) · [SHA256](../738/SHA256SUMS)

### 739　四段整数证书与2223的排除

**Four integer intervals excluding 2223**

对从零到2223的每个端点规模，给出一个门槛使第738篇严格分离成立。

For each endpoint size from zero to 2223 a threshold yields strict separation in Study 738.

Lean 内核枚举2224个参数值，同时检查除法前提、正性、单调区间和严格平方比较。

The Lean kernel enumerates 2224 inputs, checking denominator conditions, positivity, monotonicity range and strict comparison.

[中文稿](../739/ZH.md) · [English](../739/EN.md) · [中文 PDF](../739/ZH.pdf) · [English PDF](../739/EN.pdf) · [Lean](../739/P739.lean) · [Build](../739/build.log) · [Checks](../739/check.log) · [Pages](../739/visual.log) · [Replay](../739/proof.zip) · [SHA256](../739/SHA256SUMS)

### 740　全偶表的精确损失与等号条件

**Exact loss and equality conditions on even tables**

全偶时，三十倍彼得森数加二倍修正数至少4448加奇修正数。所有浪费可分成两类整数损失。

With all tables even, thirty times the Petersen count plus twice the correction count is at least 4448 plus the odd correction count. Two integer losses account for all slack.

Lean 验证逐表分解、零损失分类和合计消元。

Lean verifies the table decomposition, zero-loss classification and aggregate elimination.

[中文稿](../740/ZH.md) · [English](../740/EN.md) · [中文 PDF](../740/ZH.pdf) · [English PDF](../740/EN.pdf) · [Lean](../740/P740.lean) · [Build](../740/build.log) · [Checks](../740/check.log) · [Pages](../740/visual.log) · [Replay](../740/proof.zip) · [SHA256](../740/SHA256SUMS)

## V　修正与彼得森计数 · V   Corrections and Petersen counts

### 741　按实际次序计算被删边

**Charging peeled edges in their actual order**

把逐点删除的见证邻点分为起始集和先删点，得到仅按一次计入内部边的混合估计。

Splitting witnesses between the initial set and earlier deletions gives a mixing bound counting internal edges just once.

Lean 对任意逐步记录证明前缀收费，并检查移谱系数。

Lean proves prefix accounting for arbitrary records and checks the shifted coefficients.

[中文稿](../741/ZH.md) · [English](../741/EN.md) · [中文 PDF](../741/ZH.pdf) · [English PDF](../741/EN.pdf) · [Lean](../741/P741.lean) · [Build](../741/build.log) · [Checks](../741/check.log) · [Pages](../741/visual.log) · [Replay](../741/proof.zip) · [SHA256](../741/SHA256SUMS)

### 742　二倍起始权的移谱不等式

**Shifted mixing with doubled initial weight**

用两种权的真实方差检验删除前缀，在22度门槛下同时排除起始集至多1076点的全部151步记录。

Using the true variance of the two weights excludes every 151-step prefix with at most 1076 initial points at the degree 22 threshold.

Lean 核验全部1077个规模的正间隙与严格比较。

Lean checks positive gaps and strict separation for all 1077 sizes.

[中文稿](../742/ZH.md) · [English](../742/EN.md) · [中文 PDF](../742/ZH.pdf) · [English PDF](../742/EN.pdf) · [Lean](../742/P742.lean) · [Build](../742/build.log) · [Checks](../742/check.log) · [Pages](../742/visual.log) · [Replay](../742/proof.zip) · [SHA256](../742/SHA256SUMS)

### 743　连通余图与高异常度端点的1077界

**A connected remainder and the endpoint bound of 1077**

全偶分支中，异常端点数加上其中异常度至少22的端点数至少为1077。若接近下界，非零边界行与剥离步数均受限制。

With even tables, departure endpoints plus those of departure degree at least 22 total at least 1077. Near equality restricts both nonzero boundary rows and peeling length.

Lean 检查无边混合矛盾以及秩上下界给出的总松弛。

Lean checks separation by mixing and total slack from the two rank bounds.

[中文稿](../743/ZH.md) · [English](../743/EN.md) · [中文 PDF](../743/ZH.pdf) · [English PDF](../743/EN.pdf) · [Lean](../743/P743.lean) · [Build](../743/build.log) · [Checks](../743/check.log) · [Pages](../743/visual.log) · [Replay](../743/proof.zip) · [SHA256](../743/SHA256SUMS)

### 744　保留修正集中度的431副本界

**A 431-copy bound retaining correction concentration**

全偶时五倍副本数加二倍修正数至少2154。非零修正向少数端点集中或接触高度端点时可再增加。无修正时至少431个副本。

With even tables five times the copy count plus twice the corrections is at least 2154. Concentration of corrections or contact with high endpoints adds a surcharge. Zero corrections imply at least 431 copies.

Lean 证明局部收费、集中度扣除和取整。

Lean proves local charges, the concentration adjustment and rounding.

[中文稿](../744/ZH.md) · [English](../744/EN.md) · [中文 PDF](../744/ZH.pdf) · [English PDF](../744/EN.pdf) · [Lean](../744/P744.lean) · [Build](../744/build.log) · [Checks](../744/check.log) · [Pages](../744/visual.log) · [Replay](../744/proof.zip) · [SHA256](../744/SHA256SUMS)

### 745　共同中心的三角容量与整数包络

**Triangle capacity and an integer envelope at a common centre**

方向为零时，把一个中心接到的奇表数同其副本数联系起来，在七个与九个活动邻点之间得到一条局部线性上界。

With zero directions, linking assigned odd pairs to incident copies gives a local linear majorant pinned at seven and nine active neighbours.

Lean 检查58种邻点数的局部上界及超额转移。

Lean checks the local bound for all 58 possible neighbour counts and the transfer of excess.

[中文稿](../745/ZH.md) · [English](../745/EN.md) · [中文 PDF](../745/ZH.pdf) · [English PDF](../745/EN.pdf) · [Lean](../745/P745.lean) · [Build](../745/build.log) · [Checks](../745/check.log) · [Pages](../745/visual.log) · [Replay](../745/proof.zip) · [SHA256](../745/SHA256SUMS)

### 746　外部中心的扣除与副本余量的分配

**External centres and allocation of surplus incidences**

支撑内中心的超额副本与外部中心副本共用同一余量，将二阶约束转成只含支撑、奇表及修正数的必要条件。

Surplus copies at internal centres share one allowance with external centre incidences, converting a second moment to a constraint on support, odd pairs and corrections.

Lean 检查从中心矩、内部与外部容量、联合余量到合计不等式的消元。

Lean eliminates the centre moment, internal and external capacities and the shared allowance.

[中文稿](../746/ZH.md) · [English](../746/EN.md) · [中文 PDF](../746/ZH.pdf) · [English PDF](../746/EN.pdf) · [Lean](../746/P746.lean) · [Build](../746/build.log) · [Checks](../746/check.log) · [Pages](../746/visual.log) · [Replay](../746/proof.zip) · [SHA256](../746/SHA256SUMS)

### 747　两名高接触伙伴与短支撑的126界

**Two high-contact partners and a bound of 126 on short supports**

零方向、有奇表且支撑不足165时，副本数与奇修正表数之和至少126。

With zero directions, positive odd support and fewer than 165 active vertices, copies plus odd corrections total at least 126.

Lean 验证全重列的二次消元及两伙伴情形的计数矛盾。

Lean verifies quadratic elimination for heavy columns and the counting contradiction for two partners.

[中文稿](../747/ZH.md) · [English](../747/EN.md) · [中文 PDF](../747/ZH.pdf) · [English PDF](../747/EN.pdf) · [Lean](../747/P747.lean) · [Build](../747/build.log) · [Checks](../747/check.log) · [Pages](../747/visual.log) · [Replay](../747/proof.zip) · [SHA256](../747/SHA256SUMS)

### 748　用三十点覆盖约束五圈费用

**A thirty-vertex cover constraint on pentagon costs**

在165至318个活动点的零方向情形中，覆盖下限迫使五圈以外保留足够多的重列，副本数与奇修正数之和至少126。

At 165 to 318 active vertices with zero directions, the cover floor forces enough heavy columns outside a pentagon to give at least 126 copies plus odd corrections.

Lean 核验分段的森林、五圈及覆盖预算。

Lean checks the interval budgets for forests, pentagons and covers.

[中文稿](../748/ZH.md) · [English](../748/EN.md) · [中文 PDF](../748/ZH.pdf) · [English PDF](../748/EN.pdf) · [Lean](../748/P748.lean) · [Build](../748/build.log) · [Checks](../748/check.log) · [Pages](../748/visual.log) · [Replay](../748/proof.zip) · [SHA256](../748/SHA256SUMS)

### 749　大支撑上低副本关联点的伙伴数

**Partners of low-incidence vertices on large supports**

零方向且支撑至少319时，副本数与奇修正数之和至少126。通过两次使用接触二阶矩，不必把伙伴数的最坏上限用于全部长度。

With zero directions and support at least 319, copies plus odd corrections total at least 126. Using the contact second moment twice avoids a single worst-case bound on the partner count.

Lean 核验两个小区间以及大区间内两次收紧的整数推导。

Lean checks the two shorter intervals and the two successive integer bounds on the longer one.

[中文稿](../749/ZH.md) · [English](../749/EN.md) · [中文 PDF](../749/ZH.pdf) · [English PDF](../749/EN.pdf) · [Lean](../749/P749.lean) · [Build](../749/build.log) · [Checks](../749/check.log) · [Pages](../749/visual.log) · [Replay](../749/proof.zip) · [SHA256](../749/SHA256SUMS)

### 750　彼得森副本、交换修正与零副本障碍

**Petersen copies, exchange corrections and obstructions to zero copies**

任一假设的57度直径二摩尔图满足三十倍彼得森数加非零修正数至少872。修正全零时至少126个副本。我们给出零副本仍需满足的两套条件。

Every hypothetical degree-57 diameter-two Moore graph requires thirty times its Petersen count plus nonzero corrections to reach 872. Zero corrections force at least 126 copies. Two sets of necessary conditions remain for zero copies.

Lean 在本篇合并计数接口并排除低修正下的零副本。合订证明另接入逐表恒等式、分段证书和删除预算。

Lean combines count interfaces and excludes zero copies at low correction levels. The collected proof additionally links table identities, interval certificates and deletion budgets.

[中文稿](../750/ZH.md) · [English](../750/EN.md) · [中文 PDF](../750/ZH.pdf) · [English PDF](../750/EN.pdf) · [Lean](../750/P750.lean) · [Build](../750/build.log) · [Checks](../750/check.log) · [Pages](../750/visual.log) · [Replay](../750/proof.zip) · [SHA256](../750/SHA256SUMS)
