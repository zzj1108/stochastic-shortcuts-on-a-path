# 57度摩尔图中的彼得森计数 · Studies 751–800

Zijia Zhang · 2026-12-29 · ChatGPT 协助研究与写作 · AI-assisted working papers · 未经同行评审

[项目首页](../../README.md) · [第800篇](../../papers/800.md) · [中文合订本](Moore-751-800-ZH.pdf) · [English volume](Moore-751-800-EN.pdf) · [完整复现包](Moore-751-800-Verified.zip) · [SHA-256](SHA256SUMS)

## 本批结论

先读第800篇。以参数 (3250,57,0,1) 的假设简单图为前提。按诱导顶点集计彼得森副本数 P。每条非边有一张表，e 为3080个分离运输中的偶置换数，T 为分解出的二循环总数，修正为 T 减 e。d 计非零修正，m 计奇修正。b 计 e 偏离1540的表，B 计 e 为奇的表。用 H 表示奇表图，D 表示原图邻接乘 H 后在原图边上的模二读数。

每张表的损失是 p 加非零修正指示量减偏离指示量，其中 p 是经过两端的副本数。L 为损失总和。由 p+T=1540 及对副本中非边的双计数，30P+d=b+L，且 L 非负。下表列出两批推导得到的下界，按条件使用。

| 条件 | 第750篇 | 第800篇 |
|---|---|---|
| 全部分支 | 30P+d ≥ 872+L | 30P+d ≥ 1208+L |
| B > 0 | 30P+m ≥ B ≥ 872 | 30P+m ≥ B ≥ 1208 |
| D 不对称 | B ≥ 1425，m ≥ 1425 | B ≥ 1660，m ≥ 1624 |
| B > 0 且 D 为零 | P+m ≥ 126，B ≥ 1858 | 沿用同一结论 |
| B = 0 | b ≥ 2224，5P+2d ≥ 2154 | b ≥ 2229，5P+2d ≥ 2266，30P+2d ≥ 4458+m |
| d = 0 | P ≥ 126，全偶时 P ≥ 431 | P ≥ 126，全偶时 P ≥ 454 |

**尚待解决的问题**　若 P 为零，逐表有修正等于1540减 e。由此 m=B 且 d=b。第一种可能是 m 至少1208，第二种是 m 为零且 d 至少2229。第798与799篇将这两项分别转化为无序三元组的条件。证明这两种情形都不可能仍需新的论证。本文没有证明无条件的彼得森正下界或判定57度摩尔图的存在性。

## Results and reading order

Read Study 800 first. In a hypothetical simple graph with parameters (3250,57,0,1), P counts induced Petersen vertex sets. For each nonedge, let e count even transports and T count all transpositions in their cycle decompositions. The d nonzero corrections T minus e include m odd corrections. Let B count odd e. The combined inequality is 30P+d ≥ 1208+L, where L is the nonnegative loss from repetition and cancellation. When d vanishes the bound is P ≥ 126, rising to 454 if B also vanishes. At zero P the alternatives are m ≥ 1208 or m = 0 with d ≥ 2229. Neither has been excluded.

| 分部 | 读法 | Proof route |
|---|---|---|
| I · 751–760 | 奇表图、方向矩阵、根费用与零行 | Binary identities and local estimates |
| II · 761–770 | 同时覆盖两张图，排除1至1206的偶数支撑 | Common covers and the 1208 floor |
| III · 771–780 | 比较最小割与其余割，单独追踪奇修正 | Asymmetric directions and odd corrections |
| IV · 781–790 | 剩余实谱的行列式与方差，1231秩和604点覆盖 | Shifted determinant, rank and cover size |
| V · 791–800 | 2229张表、四个度数门槛、三元组及总结 | Departure certificate, degree tails and triple weights |

## 形式化范围 · Formal scope

[Series.lean](Series.lean) · [联合编译记录](Series.log) · [逐篇记录及哈希](verification.json) · [全量重放日志](replay_all.log)

逐篇源码共有 91 条 theorem 声明，包含辅助引理。联合文件复用这50篇的证明，并附上第738篇的仿射推论。所有编译均使用 Lean 4.19.0 的 Std。各篇的核验范围说明区分内核证明、计算检查与正文中的证明。

- **Bridge.Table** requires the local counting identity. The list proofs establish the aggregate loss, odd support inequalities and equality of supports at zero copies. Identifying this list with a particular graph and counting its copies are inputs.
- **S770.Record** assumes the common-cover lower bound and the inequalities obtained from the binary graph. The low-support contradiction uses these data. The small-correction estimate for zero directions is inherited from earlier studies.
- **S788.Packet** encodes the four possible multiplicity budgets. Deriving these from signed adjacency, the integral lattice and the pointwise logarithm bound remains a mathematical argument in the text.
- **Bridge.EvenData** assumes the excess inequality for a 604-vertex cover, the peeling and boundary rank conditions and the aggregate vertex price. The kernel checks the 2229-value scan, selects one of seven intervals, transports four endpoint tests and combines their ranks and charges.
- **Bridge.finalBound** takes **Bridge.Inputs**. This is a conditional proof. A derivation of every input directly from the graph axioms remains open in the formalization.

这是一组连贯的研究工作稿，含短引理和计算札记，未经过同行评审。篇数及声明数均不代表独立成果数量。These are linked working papers of varying lengths. No priority claim is made.

## 复现 · Reproduction

解压完整复现包，在该目录中执行以下命令。Lean 4.19.0 使用 Std。重建页面使用 Python 3.12、PyMuPDF 1.26.6 与 Pillow 13.0.0。

```sh
PAGES=1 sh replay_all.sh
python bind_volumes.py
```

The first command checks the manifest, recompiles Series.lean, extracts each proof.zip in a fresh directory, reruns its calculations and compares the delivered PDFs and page hashes. Omit PAGES=1 to skip rendering. The second command makes navigable collected volumes and rechecks every imported page. Each individual proof.zip also works on its own via sh replay.sh. The four page counts per item are Chinese body and total, then English body and total. Rendering depends on the stated environment.

## 前序依据 · Earlier studies

本次重放只覆盖第751至800篇。前序工作稿按下列固定版本查阅。 Earlier papers are referenced at this pinned revision.

[443](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/7cd8ef8a4c1886d889dcc4710daf7b98e72bf520/papers/443.md) · [615](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/7cd8ef8a4c1886d889dcc4710daf7b98e72bf520/papers/615.md) · [621](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/7cd8ef8a4c1886d889dcc4710daf7b98e72bf520/papers/621.md) · [639](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/7cd8ef8a4c1886d889dcc4710daf7b98e72bf520/papers/639.md) · [647](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/7cd8ef8a4c1886d889dcc4710daf7b98e72bf520/papers/647.md) · [651](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/7cd8ef8a4c1886d889dcc4710daf7b98e72bf520/papers/651.md) · [655](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/7cd8ef8a4c1886d889dcc4710daf7b98e72bf520/papers/655.md) · [660](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/7cd8ef8a4c1886d889dcc4710daf7b98e72bf520/papers/660.md) · [663](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/7cd8ef8a4c1886d889dcc4710daf7b98e72bf520/papers/663.md) · [664](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/7cd8ef8a4c1886d889dcc4710daf7b98e72bf520/papers/664.md) · [665](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/7cd8ef8a4c1886d889dcc4710daf7b98e72bf520/papers/665.md) · [666](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/7cd8ef8a4c1886d889dcc4710daf7b98e72bf520/papers/666.md) · [667](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/7cd8ef8a4c1886d889dcc4710daf7b98e72bf520/papers/667.md) · [668](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/7cd8ef8a4c1886d889dcc4710daf7b98e72bf520/papers/668.md) · [669](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/7cd8ef8a4c1886d889dcc4710daf7b98e72bf520/papers/669.md) · [670](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/7cd8ef8a4c1886d889dcc4710daf7b98e72bf520/papers/670.md) · [672](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/7cd8ef8a4c1886d889dcc4710daf7b98e72bf520/papers/672.md) · [679](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/7cd8ef8a4c1886d889dcc4710daf7b98e72bf520/papers/679.md) · [680](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/7cd8ef8a4c1886d889dcc4710daf7b98e72bf520/papers/680.md) · [681](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/7cd8ef8a4c1886d889dcc4710daf7b98e72bf520/papers/681.md) · [683](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/7cd8ef8a4c1886d889dcc4710daf7b98e72bf520/papers/683.md) · [684](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/7cd8ef8a4c1886d889dcc4710daf7b98e72bf520/papers/684.md) · [685](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/7cd8ef8a4c1886d889dcc4710daf7b98e72bf520/papers/685.md) · [689](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/7cd8ef8a4c1886d889dcc4710daf7b98e72bf520/papers/689.md) · [711](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/7cd8ef8a4c1886d889dcc4710daf7b98e72bf520/papers/711.md) · [720](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/7cd8ef8a4c1886d889dcc4710daf7b98e72bf520/papers/720.md) · [730](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/7cd8ef8a4c1886d889dcc4710daf7b98e72bf520/papers/730.md) · [732](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/7cd8ef8a4c1886d889dcc4710daf7b98e72bf520/papers/732.md) · [734](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/7cd8ef8a4c1886d889dcc4710daf7b98e72bf520/papers/734.md) · [735](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/7cd8ef8a4c1886d889dcc4710daf7b98e72bf520/papers/735.md) · [736](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/7cd8ef8a4c1886d889dcc4710daf7b98e72bf520/papers/736.md) · [737](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/7cd8ef8a4c1886d889dcc4710daf7b98e72bf520/papers/737.md) · [738](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/7cd8ef8a4c1886d889dcc4710daf7b98e72bf520/papers/738.md) · [740](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/7cd8ef8a4c1886d889dcc4710daf7b98e72bf520/papers/740.md) · [741](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/7cd8ef8a4c1886d889dcc4710daf7b98e72bf520/papers/741.md) · [742](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/7cd8ef8a4c1886d889dcc4710daf7b98e72bf520/papers/742.md) · [744](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/7cd8ef8a4c1886d889dcc4710daf7b98e72bf520/papers/744.md) · [747](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/7cd8ef8a4c1886d889dcc4710daf7b98e72bf520/papers/747.md) · [748](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/7cd8ef8a4c1886d889dcc4710daf7b98e72bf520/papers/748.md) · [749](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/7cd8ef8a4c1886d889dcc4710daf7b98e72bf520/papers/749.md) · [750](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/7cd8ef8a4c1886d889dcc4710daf7b98e72bf520/papers/750.md)

## 分篇目录 · Individual papers

## I　运输奇偶与局部消去 · I   Transport parity and local cancellation

### 751　分离运输的奇偶矩阵与双侧投影

**Transport parity and the two projections of the odd-table matrix**

从有向运输记录恢复一个二元矩阵 V。它同时满足两侧投影相等和原图边读数不变，把奇表与方向放入同一个线性方程。

Directed transport data yield a binary matrix V with equal opposite projections and unchanged edge readings, placing odd tables and directions in one equation.

Lean 逐坐标核验投影转换和逆向还原。图的输入恒等式由前序证明提供。

Lean verifies conversion and recovery at a coordinate. The input identities on graphs come from the earlier proofs.

[中文稿](../751/ZH.md) · [English](../751/EN.md) · [中文 PDF](../751/ZH.pdf) · [English PDF](../751/EN.pdf) · [Lean](../751/P751.lean) · [Build](../751/build.log) · [Checks](../751/check.log) · [Pages](../751/visual.log) · [Replay](../751/proof.zip) · [SHA256](../751/SHA256SUMS)

### 752　方向二步路的无碰撞展开

**Collision-free expansion of two-step directions**

在每个根 z，从邻点沿方向边再走一步，除去返回根的路，其余终点全部不同。这给出 FD 行重的精确公式及 V 行重的交叠修正。

From a root z follow a host edge and then a direction edge. Apart from returns the endpoints are distinct, giving the exact row weight of FD and the overlap correction for V.

Lean 核验不重复终点的共同邻点推理及交叠等式。

Lean checks the common-neighbour argument for distinct endpoints and the overlap accounting.

[中文稿](../752/ZH.md) · [English](../752/EN.md) · [中文 PDF](../752/ZH.pdf) · [English PDF](../752/EN.pdf) · [Lean](../752/P752.lean) · [Build](../752/build.log) · [Checks](../752/check.log) · [Pages](../752/visual.log) · [Replay](../752/proof.zip) · [SHA256](../752/SHA256SUMS)

### 753　零行的强制奇表与逆向读数

**Forced odd pairs at a zero row and a converse reading**

V 的零行在每个相邻中心都精确复制其方向邻域。一次复制给出完整的位置约束，也能从所有局部复制反推零行。

A zero V row copies the direction neighbourhood of every adjacent centre exactly. The full collection of local copies also characterises zero rows.

Lean 检查逐位置恢复和从相同读数推出二元行消失。

Lean checks coordinate recovery and row cancellation from equal readings.

[中文稿](../753/ZH.md) · [English](../753/EN.md) · [中文 PDF](../753/ZH.pdf) · [English PDF](../753/EN.pdf) · [Lean](../753/P753.lean) · [Build](../753/build.log) · [Checks](../753/check.log) · [Pages](../753/visual.log) · [Replay](../753/proof.zip) · [SHA256](../753/SHA256SUMS)

### 754　非零行的闭邻域费用与截断

**Closed-neighbourhood costs for nonzero rows**

若 z 邻接 x 且 V 的 z 行非零，则 z 的两类奇表费用之和至少为112与58加根度差两者的较小值。

If z neighbours x and row z of V is nonzero, the combined odd-table charge at z is at least the minimum of 112 and 58 plus the degree gap at x.

Lean 核验小行重的整数禁区以及两个分支的统一下界。

Lean checks the gap for small integer weights and unifies the two bounds.

[中文稿](../754/ZH.md) · [English](../754/EN.md) · [中文 PDF](../754/ZH.pdf) · [English PDF](../754/EN.pdf) · [Lean](../754/P754.lean) · [Build](../754/build.log) · [Checks](../754/check.log) · [Pages](../754/visual.log) · [Replay](../754/proof.zip) · [SHA256](../754/SHA256SUMS)

### 755　双重消去的精确局部余量

**Exact local slack for double cancellation**

V 零行既消去邻接加和又强制方向复制。我们分离这两笔费用，给出取等时所有输入行的分割规律。

A zero V row cancels a neighbour sum and forces direction replication. Separating the two costs yields a partition rule at equality.

Lean 检查逐项偶数余量与总费用的合并。

Lean checks even coordinate slack and aggregation of the costs.

[中文稿](../755/ZH.md) · [English](../755/EN.md) · [中文 PDF](../755/ZH.pdf) · [English PDF](../755/EN.pdf) · [Lean](../755/P755.lean) · [Build](../755/build.log) · [Checks](../755/check.log) · [Pages](../755/visual.log) · [Replay](../755/proof.zip) · [SHA256](../755/SHA256SUMS)

### 756　逐根总度恒等式与整行估计

**A rooted degree identity and a full-row bound**

给定根的奇表度、方向度以及零行邻点数，所有邻点的费用能直接约束全图奇表总数，无需先找一条低度边。

The odd degree, direction degree and number of zero-row neighbours at one root constrain the total odd count without first choosing a low-degree edge.

Lean 证明57个任意分类记录的列表求和以及全图费用消元。

Lean proves a list sum for any classification of 57 records and eliminates its total.

[中文稿](../756/ZH.md) · [English](../756/EN.md) · [中文 PDF](../756/ZH.pdf) · [English PDF](../756/EN.pdf) · [Lean](../756/P756.lean) · [Build](../756/build.log) · [Checks](../756/check.log) · [Pages](../756/visual.log) · [Replay](../756/proof.zip) · [SHA256](../756/SHA256SUMS)

### 757　截断两侧的根度禁区

**Root-degree gaps on either side of truncation**

若奇表总数至多1206，则方向度低于十二的点，其奇表度要么很大，要么必须有许多零行邻点。截断以上的统一下限为72。

At most 1206 odd tables force a dichotomy at small direction degree. Either odd degree is large or many neighbours have zero rows. The uniform floor above truncation is 72.

Lean 检查截断侧的偶数进位及另一侧的精确改写。

Lean checks even rounding above truncation and exact rearrangement below it.

[中文稿](../757/ZH.md) · [English](../757/EN.md) · [中文 PDF](../757/ZH.pdf) · [English PDF](../757/EN.pdf) · [Lean](../757/P757.lean) · [Build](../757/build.log) · [Checks](../757/check.log) · [Pages](../757/visual.log) · [Replay](../757/proof.zip) · [SHA256](../757/SHA256SUMS)

### 758　奇表两端的零行单射

**Injecting zero rows into the opposite odd neighbourhood**

每条奇表边上，一端的零行邻点数严格小于另一端的奇表度。所有可用见证点可按中心分组，组内剩余个数为偶。

On every odd pair the number of zero-row neighbours at one end is strictly below the opposite odd degree. Witnesses split by centre with even surplus per group.

Lean 从非空分组与互异选择核验容量，给出取等刻画。

Lean checks capacity and equality from nonempty disjoint groups.

[中文稿](../758/ZH.md) · [English](../758/EN.md) · [中文 PDF](../758/ZH.pdf) · [English PDF](../758/EN.pdf) · [Lean](../758/P758.lean) · [Build](../758/build.log) · [Checks](../758/check.log) · [Pages](../758/visual.log) · [Replay](../758/proof.zip) · [SHA256](../758/SHA256SUMS)

### 759　方向边的分组费用与奇偶补位

**Group costs and parity rounding on direction edges**

方向边给出的限制比单纯比较两端奇表度更细。各邻接方向所需费用可以相加，零行数为偶时还需增加一位。

A direction edge provides more than a comparison of odd degrees. Charges from distinct directions add, with one extra entry for even zero counts.

Lean 核验向上取奇数及任意方向列表的分摊。

Lean checks rounding up to an odd integer and allocation over lists of directions.

[中文稿](../759/ZH.md) · [English](../759/EN.md) · [中文 PDF](../759/ZH.pdf) · [English PDF](../759/EN.pdf) · [Lean](../759/P759.lean) · [Build](../759/build.log) · [Checks](../759/check.log) · [Pages](../759/visual.log) · [Replay](../759/proof.zip) · [SHA256](../759/SHA256SUMS)

### 760　低方向度与非截断点的分段约束

**Piecewise constraints on unsaturated low directions**

二倍奇表数至多2412时，未超过截断门槛且方向度至多十的点至少有十二名零行邻点。方向度十二与十四也有单独的下限。

At doubled odd count at most 2412 a vertex below truncation with direction degree at most ten has at least twelve zero-row neighbours. Degrees twelve and fourteen have separate floors.

Lean 逐项检查全部偶方向度与零行数的必要条件，含门槛的取整。

Lean checks the necessary conditions for all even direction degrees and zero counts, including rounding.

[中文稿](../760/ZH.md) · [English](../760/EN.md) · [中文 PDF](../760/ZH.pdf) · [English PDF](../760/EN.pdf) · [Lean](../760/P760.lean) · [Build](../760/build.log) · [Checks](../760/check.log) · [Pages](../760/visual.log) · [Replay](../760/proof.zip) · [SHA256](../760/SHA256SUMS)

## II　两张图的共同覆盖 · II   Covering both graphs

### 761　奇表覆盖的平方缺口

**A square gap forcing a cover of odd pairs**

若方向对称且奇表数至多1206，每条奇表边至少一端满足方向度达到十二，或者奇表度超过方向度加54。

With symmetric directions and at most 1206 odd pairs, each odd edge has an end of direction degree at least twelve or odd degree more than 54 above direction degree.

Lean 检查端点替换及全部低度平方预算。

Lean checks endpoint substitution and all low-degree square budgets.

[中文稿](../761/ZH.md) · [English](../761/EN.md) · [中文 PDF](../761/ZH.pdf) · [English PDF](../761/EN.pdf) · [Lean](../761/P761.lean) · [Build](../761/build.log) · [Checks](../761/check.log) · [Pages](../761/visual.log) · [Replay](../761/proof.zip) · [SHA256](../761/SHA256SUMS)

### 762　排除共同覆盖之外的方向边

**Excluding direction edges outside the same cover**

第761篇的顶点集也覆盖方向图。这里按两端零行数排序，奇表度的次序无须相同。

The vertex set of Study 761 also covers the direction graph. This time order the endpoints by zero-row counts, independently of odd degrees.

Lean 检验单调代入与方向度、零行数的有限下界。

Lean checks monotone substitution and the finite lower bound over directions and zero counts.

[中文稿](../762/ZH.md) · [English](../762/EN.md) · [中文 PDF](../762/ZH.pdf) · [English PDF](../762/EN.pdf) · [Lean](../762/P762.lean) · [Build](../762/build.log) · [Checks](../762/check.log) · [Pages](../762/visual.log) · [Replay](../762/proof.zip) · [SHA256](../762/SHA256SUMS)

### 763　零行复制的全局守恒式

**A global identity for zero-row replication**

方向对称时，所有中心的复制面积之和恰是 V 零行点上的奇表度总和。因此在任意方向活动点集上，可以同时计入本点度和复制面积。

For symmetric directions the sum of replication counts equals total odd degree at zero V rows. Any set of direction-active points may therefore charge both its own degrees and replication.

Lean 在任意有限列表上证明两笔费用可相加的条件。

Lean checks the disjoint-charge rule on arbitrary lists.

[中文稿](../763/ZH.md) · [English](../763/EN.md) · [中文 PDF](../763/ZH.pdf) · [English PDF](../763/EN.pdf) · [Lean](../763/P763.lean) · [Build](../763/build.log) · [Checks](../763/check.log) · [Pages](../763/visual.log) · [Replay](../763/proof.zip) · [SHA256](../763/SHA256SUMS)

### 764　覆盖外方向的十二单位附加费用

**A twelve-unit premium on exterior directions**

设二倍奇表数至多2412。对共同覆盖内的点，每条通向覆盖外的方向除基本单位外还需十二个奇表伙伴。

At doubled odd count at most 2412, every direction leaving the common cover needs twelve odd partners above the base unit at its inside endpoint.

Lean 核验混合角组的费用以及内部方向数下限。

Lean checks the mixed-group price and resulting minimum internal direction count.

[中文稿](../764/ZH.md) · [English](../764/EN.md) · [中文 PDF](../764/ZH.pdf) · [English PDF](../764/EN.pdf) · [Lean](../764/P764.lean) · [Build](../764/build.log) · [Checks](../764/check.log) · [Pages](../764/visual.log) · [Replay](../764/proof.zip) · [SHA256](../764/SHA256SUMS)

### 765　有向接触的二阶矩及整数切线

**The second moment of directed contacts and integer tangents**

对覆盖内任意子集，方向内部度的二阶阶乘矩至多为覆盖点的有序对数。整数切线在两个连续度数上同时取等。

On any subset of a cover, the factorial second moment of internal direction degrees is at most its ordered pair count. An integer tangent is tight at two consecutive degrees.

Lean 证明任意自然数切点的逐项不等式。

Lean proves the pointwise bound for any natural breakpoint.

[中文稿](../765/ZH.md) · [English](../765/EN.md) · [中文 PDF](../765/ZH.pdf) · [English PDF](../765/EN.pdf) · [Lean](../765/P765.lean) · [Build](../765/build.log) · [Checks](../765/check.log) · [Pages](../765/visual.log) · [Replay](../765/proof.zip) · [SHA256](../765/SHA256SUMS)

### 766　十一处切线与小覆盖总价

**The tangent at eleven and a price for small covers**

在二倍奇表数至多2412时，标准共同覆盖的奇表度总和 K 至少为72倍覆盖大小减去一个二次修正。

At doubled odd count at most 2412, odd degree sum K on the canonical common cover is bounded below by 72 times its size less a quadratic correction.

Lean 证明单点线性合成和两部分合计。

Lean proves the pointwise combination and two-part summation.

[中文稿](../766/ZH.md) · [English](../766/EN.md) · [中文 PDF](../766/ZH.pdf) · [English PDF](../766/EN.pdf) · [Lean](../766/P766.lean) · [Build](../766/build.log) · [Checks](../766/check.log) · [Pages](../766/visual.log) · [Replay](../766/proof.zip) · [SHA256](../766/SHA256SUMS)

### 767　两份不同总价的耦合与大覆盖界

**Coupling two budgets to control large covers**

在同一覆盖上加入复制总量，二次扣除的系数下降。该估计在覆盖较大时仍强于总度预算。

Adding the replication budget on the same cover reduces the quadratic deduction. The estimate remains effective for large covers.

Lean 验证三种方向度价格和复制预算的消元。

Lean checks three degree regimes and elimination of the replication budget.

[中文稿](../767/ZH.md) · [English](../767/EN.md) · [中文 PDF](../767/ZH.pdf) · [English PDF](../767/EN.pdf) · [Lean](../767/P767.lean) · [Build](../767/build.log) · [Checks](../767/check.log) · [Pages](../767/visual.log) · [Replay](../767/proof.zip) · [SHA256](../767/SHA256SUMS)

### 768　三个覆盖区间及全部整数证书

**Three cover intervals and a complete integer certificate**

若正奇表数至多1206，所构造的共同覆盖至多24点。证明在小段仅使用覆盖内可容纳的边数，在大段改用复制费用。

With at most 1206 positive odd pairs the constructed common cover has at most 24 vertices. The short interval uses internal pair capacity and the long interval uses replication.

Lean 核验全部202种大小并使用合计假设导出上限。

Lean checks all 202 sizes and deduces the cap from aggregate inputs.

[中文稿](../768/ZH.md) · [English](../768/EN.md) · [中文 PDF](../768/ZH.pdf) · [English PDF](../768/EN.pdf) · [Lean](../768/P768.lean) · [Build](../768/build.log) · [Checks](../768/check.log) · [Pages](../768/visual.log) · [Replay](../768/proof.zip) · [SHA256](../768/SHA256SUMS)

### 769　原图边的两次扣除与二十二点上限

**Two deductions for host edges and the cap of twenty-two**

保留覆盖内原图边的有向总数，可排除二十三与二十四两个临界大小。

Keeping the directed host edge count within the cover excludes the two boundary sizes 23 and 24.

Lean 从两种扣除以及方向点费用直接排除两个临界值。

Lean eliminates both boundary values from the two deductions and the direction costs.

[中文稿](../769/ZH.md) · [English](../769/EN.md) · [中文 PDF](../769/ZH.pdf) · [English PDF](../769/EN.pdf) · [Lean](../769/P769.lean) · [Build](../769/build.log) · [Checks](../769/check.log) · [Pages](../769/visual.log) · [Replay](../769/proof.zip) · [SHA256](../769/SHA256SUMS)

### 770　正奇表数的1208界

**A lower bound of 1208 for positive odd support**

在假设的57度直径二摩尔图中，若至少一条非边的偶运输数为奇，则这种非边至少有1208条。

In a hypothetical diameter-two Moore graph of degree 57, if any nonedge has an odd number of even transports then at least 1208 do.

Lean 将两个覆盖预算合成反证并使用总数偶性。共同覆盖的恢复定理由第663至665篇提供。

Lean combines the budgets and parity. Common-cover recovery uses Studies 663 to 665.

[中文稿](../770/ZH.md) · [English](../770/EN.md) · [中文 PDF](../770/ZH.pdf) · [English PDF](../770/EN.pdf) · [Lean](../770/P770.lean) · [Build](../770/build.log) · [Checks](../770/check.log) · [Pages](../770/visual.log) · [Replay](../770/proof.zip) · [SHA256](../770/SHA256SUMS)

## III　整体费用与奇修正 · III   Global bounds and odd corrections

### 771　不对称方向的无损投影

**Projection without symmetric directions**

方向矩阵不对称时，第751篇的线性投影仍成立。消去附加项所需的条件是割标记被邻接矩阵固定。

The projection of Study 751 survives asymmetric directions. What cancels the additional term is a cut label fixed by adjacency.

Lean 检查二元展开、固定向量消去和常数选择无关性。

Lean checks binary expansion, fixed-label cancellation and independence of the constant choice.

[中文稿](../771/ZH.md) · [English](../771/EN.md) · [中文 PDF](../771/ZH.pdf) · [English PDF](../771/EN.pdf) · [Lean](../771/P771.lean) · [Build](../771/build.log) · [Checks](../771/check.log) · [Pages](../771/visual.log) · [Replay](../771/proof.zip) · [SHA256](../771/SHA256SUMS)

### 772　固定向量的短支撑与割边界

**Short fixed supports and their edge boundary**

若二元方向不对称，奇表数和奇修正数分别至少1624。较小割侧含60点以上时可再加强。

With asymmetric directions both odd tables and odd corrections number at least 1624. A smaller cut side of at least sixty improves the estimate.

Lean 检查奇接触的矩界与所有可能的较小侧规模。

Lean checks the odd-contact moment bound and every possible smaller-side size.

[中文稿](../772/ZH.md) · [English](../772/EN.md) · [中文 PDF](../772/ZH.pdf) · [English PDF](../772/EN.pdf) · [Lean](../772/P772.lean) · [Build](../772/build.log) · [Checks](../772/check.log) · [Pages](../772/visual.log) · [Replay](../772/proof.zip) · [SHA256](../772/SHA256SUMS)

### 773　最短固定支撑的三层分解

**Three layers around a minimum fixed support**

重58的固定向量决定大小为58、1624与1568的三层。第二层可按第一层未匹配点对无重复标号，第三层每点都读出第一层的完美匹配。

A fixed vector of weight 58 determines layers of sizes 58, 1624 and 1568. The second is indexed by unmatched pairs of the first, and each third-layer point reads out a perfect matching.

Lean 验证层大小与每种顶点的邻接数。

Lean verifies sizes and neighbour counts for all three layers.

[中文稿](../773/ZH.md) · [English](../773/EN.md) · [中文 PDF](../773/ZH.pdf) · [English PDF](../773/EN.pdf) · [Lean](../773/P773.lean) · [Build](../773/build.log) · [Checks](../773/check.log) · [Pages](../773/visual.log) · [Replay](../773/proof.zip) · [SHA256](../773/SHA256SUMS)

### 774　角图关联的割内余量

**Angular incidences beyond a minimum cut**

在58点固定割侧的情形，奇表数超过1624的部分精确支付非割关联及割边上的偶数重复。

For a fixed side of size 58, the excess over 1624 pays exactly for noncut incidences and even repetitions along the cut.

Lean 对任意列表证明关联数的奇偶分拆，并核验两层总额。

Lean proves the parity split for lists and checks layer totals.

[中文稿](../774/ZH.md) · [English](../774/EN.md) · [中文 PDF](../774/ZH.pdf) · [English PDF](../774/EN.pdf) · [Lean](../774/P774.lean) · [Build](../774/build.log) · [Checks](../774/check.log) · [Pages](../774/visual.log) · [Replay](../774/proof.zip) · [SHA256](../774/SHA256SUMS)

### 775　割上方向偏置的双边矩阵限制

**Bilateral restriction on orientation imbalance**

沿最短割从 X 指向 Y 的方向数不能任意小。第一层内部的奇表必须在双边消去式中逐项被其他层支付。

Orientations from X into Y on the minimum cut cannot be arbitrarily rare. Odd pairs inside the first layer require cancellation supplied by the other layers.

Lean 核验第一层的费用和定向数下界。

Lean checks first-layer accounting and the lower bound on orientation count.

[中文稿](../775/ZH.md) · [English](../775/EN.md) · [中文 PDF](../775/ZH.pdf) · [English PDF](../775/EN.pdf) · [Lean](../775/P775.lean) · [Build](../775/build.log) · [Checks](../775/check.log) · [Pages](../775/visual.log) · [Replay](../775/proof.zip) · [SHA256](../775/SHA256SUMS)

### 776　第三层非零行的五十六单位费用

**A charge of fifty-six per nonzero third-layer row**

即使方向不对称，AH 在第三层的每个非零行也迫使邻域额外费用至少56。由此得到非零行数与总余量的线性上界。

Even without symmetric directions each nonzero row of AH in the third layer requires at least 56 additional units in its neighbourhood. This bounds their count by the surplus.

Lean 验证小、大行重的分叉以及第三层求和。

Lean checks the small and large weight alternatives and the sum over the third layer.

[中文稿](../776/ZH.md) · [English](../776/EN.md) · [中文 PDF](../776/ZH.pdf) · [English PDF](../776/EN.pdf) · [Lean](../776/P776.lean) · [Build](../776/build.log) · [Checks](../776/check.log) · [Pages](../776/visual.log) · [Replay](../776/proof.zip) · [SHA256](../776/SHA256SUMS)

### 777　第二层伙伴与第三层的二十七重见证

**Second-layer partners and twenty-seven third-layer witnesses**

第二层若有一个奇表伙伴仍在第二层且奇表度为二，原点的28个第三层邻点中至少27个产生非零投影。

A second-layer point with a degree-two odd partner in the same layer has at least 27 nonzero projections among its 28 third-layer neighbours.

Lean 检查相消例外、层间双计数及总方向预算。

Lean checks cancellation exceptions, cross-layer double counting and total orientation costs.

[中文稿](../777/ZH.md) · [English](../777/EN.md) · [中文 PDF](../777/ZH.pdf) · [English PDF](../777/EN.pdf) · [Lean](../777/P777.lean) · [Build](../777/build.log) · [Checks](../777/check.log) · [Pages](../777/visual.log) · [Replay](../777/proof.zip) · [SHA256](../777/SHA256SUMS)

### 778　最小固定割的额外四十二张奇表

**Forty-two additional odd pairs at the minimum fixed cut**

若方向不对称且有58点割侧，奇表数至少1666。仅计算割边只能保证1624。

With asymmetric directions and a 58-point side, at least 1666 odd pairs are necessary. The cut alone yields 1624.

Lean 对三层矩阵的合计约束作整数消元。

Lean eliminates the aggregate constraints from the three layers.

[中文稿](../778/ZH.md) · [English](../778/EN.md) · [中文 PDF](../778/ZH.pdf) · [English PDF](../778/EN.pdf) · [Lean](../778/P778.lean) · [Build](../778/build.log) · [Checks](../778/check.log) · [Pages](../778/visual.log) · [Replay](../778/proof.zip) · [SHA256](../778/SHA256SUMS)

### 779　方向不对称的1660门槛及两类奇性

**A threshold of 1660 for asymmetric directions**

方向不对称时，奇表至少1660张，奇修正至少1624张。两项下界使用的矩阵条件不同。

Asymmetric directions require at least 1660 odd tables and 1624 odd corrections. These floors use different matrix properties.

Lean 逐个排除非最小割的小规模，并合并最小割分支。

Lean excludes every smaller cost at nonminimum cuts and joins the minimum-cut case.

[中文稿](../779/ZH.md) · [English](../779/EN.md) · [中文 PDF](../779/ZH.pdf) · [English PDF](../779/EN.pdf) · [Lean](../779/P779.lean) · [Build](../779/build.log) · [Checks](../779/check.log) · [Pages](../779/visual.log) · [Replay](../779/proof.zip) · [SHA256](../779/SHA256SUMS)

### 780　方向的三种状态与奇修正成本

**Three directional regimes and the cost in odd corrections**

若奇表存在，则非零对称方向、零方向和不对称方向分别要求至少1208、1858、1660张奇表。零副本时这些要求逐项落到奇修正上。

With positive support, nonzero symmetric, zero and asymmetric directions respectively require at least 1208, 1858 and 1660 odd pairs. With no copies these are costs in odd corrections.

Lean 检查三种状态下的修正下界、取等及小修正排除。

Lean checks correction floors, equality and exclusion at low correction counts across the three regimes.

[中文稿](../780/ZH.md) · [English](../780/EN.md) · [中文 PDF](../780/ZH.pdf) · [English PDF](../780/EN.pdf) · [Lean](../780/P780.lean) · [Build](../780/build.log) · [Checks](../780/check.log) · [Pages](../780/visual.log) · [Replay](../780/proof.zip) · [SHA256](../780/SHA256SUMS)

## IV　全偶表的谱约束 · IV   Spectral constraints on even tables

### 781　全偶表的剩余谱与整数子空间

**Residual spectra and integral subspaces for even tables**

把赋号邻接的核特征值移走后，剩余空间仍有整系数表示，其模二核维数可由特征多项式精确读出。

Removing kernel eigenvalues from signed adjacency leaves an integral representation whose binary nullity can be read from the characteristic polynomial.

Lean 检查二元算子关系下的核稳定步骤。格基构造与特征多项式分解在正文。

Lean checks kernel stabilisation under the binary operator relation. The lattice and characteristic polynomial arguments are in the text.

[中文稿](../781/ZH.md) · [English](../781/EN.md) · [中文 PDF](../781/ZH.pdf) · [English PDF](../781/EN.pdf) · [Lean](../781/P781.lean) · [Build](../781/build.log) · [Checks](../781/check.log) · [Pages](../781/visual.log) · [Replay](../781/proof.zip) · [SHA256](../781/SHA256SUMS)

### 782　整根七的三次共轭族与六的平移

**The cubic family at root seven and translation by six**

在谱秩最弱的整根七分支，删去核及负六特征空间后，剩余平移行列式带有可计数的二因子。

In the weakest rank case at root seven, removing the kernel and the minus-six eigenspace gives a shifted determinant with a quantified factor of two.

Lean 核验模二因子预算以及平移因子的系数关系。

Lean checks binary factor budgets and the coefficient relation after translation.

[中文稿](../782/ZH.md) · [English](../782/EN.md) · [中文 PDF](../782/ZH.pdf) · [English PDF](../782/EN.pdf) · [Lean](../782/P782.lean) · [Build](../782/build.log) · [Checks](../782/check.log) · [Pages](../782/visual.log) · [Replay](../782/proof.zip) · [SHA256](../782/SHA256SUMS)

### 783　三个整数矩与共轭代价的精确核算

**Three integral moments and exact conjugate charges**

在删去七和三次族后的整个剩余谱上，给出二次多项式的一次和、平方和及平移平方和。这三项都只需要四阶闭走。

On the entire spectrum remaining after seven and the cubic family we compute a quadratic sum, its squared norm and a translated square sum from closed walks through order four.

Lean 检查常数、三次幂和贡献及剩余和的整数化。

Lean checks constants, power-sum contributions and integer residual identities.

[中文稿](../783/ZH.md) · [English](../783/EN.md) · [中文 PDF](../783/ZH.pdf) · [English PDF](../783/EN.pdf) · [Lean](../783/P783.lean) · [Build](../783/build.log) · [Checks](../783/check.log) · [Pages](../783/visual.log) · [Replay](../783/proof.zip) · [SHA256](../783/SHA256SUMS)

### 784　剩余平方的再中心化与三次重数上限

**Recentering the residual square to limit cubic multiplicity**

若混合谱的剩余维数至多1230，三次共轭族的重数至多297。该限制只需在剩余特征值上将原二次式平移60。

At residual dimension at most 1230 the cubic multiplicity is at most 297. The restriction uses a translation by 60 applied only on the remaining eigenvalues.

Lean 从三个矩条件及维数关系推出重数上限。

Lean deduces the multiplicity cap from the moment conditions and the dimension relation.

[中文稿](../784/ZH.md) · [English](../784/EN.md) · [中文 PDF](../784/ZH.pdf) · [English PDF](../784/EN.pdf) · [Lean](../784/P784.lean) · [Build](../784/build.log) · [Checks](../784/check.log) · [Pages](../784/visual.log) · [Replay](../784/proof.zip) · [SHA256](../784/SHA256SUMS)

### 785　在负六附近控制对数损失

**Controlling logarithmic loss near minus six**

给出剩余谱的逐点下界，将小于一的平移距离显式纳入。证明仅需一条对数切线和一个负判别式。

A pointwise lower bound for residual eigenvalues explicitly handles shifted distances below one using a logarithmic tangent and a negative discriminant.

Lean 核验整数判别式和有理常数。实对数估计与连续区间证明在正文。

Lean checks the integer discriminant and rational constants. Real logarithms and the continuous interval argument are in the text.

[中文稿](../785/ZH.md) · [English](../785/EN.md) · [中文 PDF](../785/ZH.pdf) · [English PDF](../785/EN.pdf) · [Lean](../785/P785.lean) · [Build](../785/build.log) · [Checks](../785/check.log) · [Pages](../785/visual.log) · [Replay](../785/proof.zip) · [SHA256](../785/SHA256SUMS)

### 786　完整实谱上的对数平方证书

**A logarithmic square certificate on the full spectral interval**

对绝对值至多57且不等于负六的实根，二次式的平方加24倍平移平方控制平移距离的对数。负六单独收费。

For real roots of absolute value at most 57 other than minus six, a polynomial square plus 24 translated squares controls log distance. Minus six is charged separately.

Lean 核验四个区间端点及零点的有理费用。解析延拓至各区间由正文给出。

Lean checks rational endpoint and zero charges. The text extends them over their intervals.

[中文稿](../786/ZH.md) · [English](../786/EN.md) · [中文 PDF](../786/ZH.pdf) · [English PDF](../786/EN.pdf) · [Lean](../786/P786.lean) · [Build](../786/build.log) · [Checks](../786/check.log) · [Pages](../786/visual.log) · [Replay](../786/proof.zip) · [SHA256](../786/SHA256SUMS)

### 787　删去零因子后的行列式总费用

**A determinant bound with zero factors restored**

对整根七分支的剩余谱，将格上的二进整除性与逐项实下界合并。每个平移零点还能多贡献417。

For the root-seven residual spectrum we combine lattice divisibility with a real pointwise bound. Each zero of the shift supplies 417 additional units.

Lean 检查分离零项后从整数化下界到全和的推导。格与实对数步骤见第781、782、785、786篇。

Lean combines the integer bounds after splitting off the zeros. The lattice and logarithm arguments are given in Studies 781, 782, 785 and 786.

[中文稿](../787/ZH.md) · [English](../787/EN.md) · [中文 PDF](../787/ZH.pdf) · [English PDF](../787/EN.pdf) · [Lean](../787/P787.lean) · [Build](../787/build.log) · [Checks](../787/check.log) · [Pages](../787/visual.log) · [Replay](../787/proof.zip) · [SHA256](../787/SHA256SUMS)

### 788　整根七的排除区间与四次余项的秩

**Excluding low ranks in the root-seven case**

全偶分支中，第683篇的四次余项秩至少1231。相应支撑图的点覆盖至少616，匹配至少411。

In the even branch the quartic remainder of Study 683 has rank at least 1231. Its support has vertex cover number at least 616 and matching number at least 411.

Lean 从四类重数条件证明秩及两项推论。谱分类、平方和与行列式不等式的来源在正文。

Lean deduces the rank and both consequences from four multiplicity conditions. The text identifies the spectral, square and determinant inputs.

[中文稿](../788/ZH.md) · [English](../788/EN.md) · [中文 PDF](../788/ZH.pdf) · [English PDF](../788/EN.pdf) · [Lean](../788/P788.lean) · [Build](../788/build.log) · [Checks](../788/check.log) · [Pages](../788/visual.log) · [Replay](../788/proof.zip) · [SHA256](../788/SHA256SUMS)

### 789　大分量外十二点与604点覆盖

**Twelve outliers and a cover of size 604**

全偶时对每个二至56的门槛，第734篇的联合覆盖至少604点。

In the even branch the joint cover in Study 734 contains at least 604 vertices for every threshold from two to 56.

Lean 检查切分区间的混合矛盾、累积块大小与最终覆盖预算。

Lean checks mixing on the cut interval, accumulated block sizes and the final cover budget.

[中文稿](../789/ZH.md) · [English](../789/EN.md) · [中文 PDF](../789/ZH.pdf) · [English PDF](../789/EN.pdf) · [Lean](../789/P789.lean) · [Build](../789/build.log) · [Checks](../789/check.log) · [Pages](../789/visual.log) · [Replay](../789/proof.zip) · [SHA256](../789/SHA256SUMS)

### 790　中心邻接计数的有限总体方差

**Finite population variance of centre adjacency**

对小中心集保留精确的二步矩可降低联合方差上界。新的替代多项式在整个非负区间递增。

Keeping the exact second moment for small centre sets lowers the joint variance bound. The replacement polynomial increases throughout the nonnegative range.

Lean 校验整数化矩的消项、改进条件与联合上界的单调性。

Lean checks cancellation in the scaled moment, the improvement criterion and monotonicity of the joint bound.

[中文稿](../790/ZH.md) · [English](../790/EN.md) · [中文 PDF](../790/ZH.pdf) · [English PDF](../790/EN.pdf) · [Lean](../790/P790.lean) · [Build](../790/build.log) · [Checks](../790/check.log) · [Pages](../790/visual.log) · [Replay](../790/proof.zip) · [SHA256](../790/SHA256SUMS)

## V　副本关联与零副本障碍 · V   Copy incidences and obstructions

### 791　全偶分支中至少2229张表偏离平衡

**At least 2229 departures in the all-even branch**

若各表的偶运输数均为偶数，则至少2229张表的数值偏离1540。

If every table contains an even number of even transports, at least 2229 counts differ from 1540.

Lean 内核枚举2229个参数值，同时检查除法前提、正性、单调区间和严格平方比较。

The Lean kernel enumerates 2229 inputs, checking denominator conditions, positivity, monotonicity range and strict comparison.

[中文稿](../791/ZH.md) · [English](../791/EN.md) · [中文 PDF](../791/ZH.pdf) · [English PDF](../791/EN.pdf) · [Lean](../791/P791.lean) · [Build](../791/build.log) · [Checks](../791/check.log) · [Pages](../791/visual.log) · [Replay](../791/proof.zip) · [SHA256](../791/SHA256SUMS)

### 792　有序删点的单端检验

**An endpoint test for ordered deletion**

当权重总和不超过顶点数时，删点不等式若在起始集大小的右端失败，则在整个区间失败。

While the weight sum stays within the graph order, failure of the deletion inequality at the largest starting size implies failure throughout the interval.

Lean 在自然数上证明方差单调性和严格排除的反向传递。

Lean proves variance monotonicity and backward propagation of strict exclusion over natural numbers.

[中文稿](../792/ZH.md) · [English](../792/EN.md) · [中文 PDF](../792/ZH.pdf) · [English PDF](../792/EN.pdf) · [Lean](../792/P792.lean) · [Build](../792/build.log) · [Checks](../792/check.log) · [Pages](../792/visual.log) · [Replay](../792/proof.zip) · [SHA256](../792/SHA256SUMS)

### 793　四种剩余图的统一连通判别

**Connectivity for four residual graphs**

删除至多1314点后，若余图最小度至少13，则余图连通。由此可以分别在四个门槛上消去边比值。

After at most 1314 deletions a residual graph of minimum degree at least 13 is connected. This allows separate ratio cancellation at four thresholds.

Lean 核验二层邻域规模、两部分的混合矛盾和保留规模。

Lean checks the two-layer count, the two-part mixing contradiction and the retained order.

[中文稿](../793/ZH.md) · [English](../793/EN.md) · [中文 PDF](../793/ZH.pdf) · [English PDF](../793/EN.pdf) · [Lean](../793/P793.lean) · [Build](../793/build.log) · [Checks](../793/check.log) · [Pages](../793/visual.log) · [Replay](../793/proof.zip) · [SHA256](../793/SHA256SUMS)

### 794　由边界秩读出度数分布的四个尾部

**Four degree tails from boundary rank**

全偶时每个可排除的删除前缀均给一个异常度尾部下界。不同门槛共享端点集，所得四个下界可以相加。

In the even branch every excluded deletion prefix bounds a degree tail. Four such bounds can be added because they use a common endpoint set.

Lean 从秩区间和前缀长度推出四项的下界。矩阵边界解释在正文。

Lean deduces tail bounds and their sum from the rank interval and prefix lengths. The boundary matrix argument is textual.

[中文稿](../794/ZH.md) · [English](../794/EN.md) · [中文 PDF](../794/ZH.pdf) · [English PDF](../794/EN.pdf) · [Lean](../794/P794.lean) · [Build](../794/build.log) · [Checks](../794/check.log) · [Pages](../794/visual.log) · [Replay](../794/proof.zip) · [SHA256](../794/SHA256SUMS)

### 795　七个端点区间上的4532证书

**A seven-interval certificate for 4532**

全偶时，四倍偏差端点数加上四个度数尾部至少4532。每个区间只需四次混合检验。

In the even branch four times the departure endpoint count plus the four degree tails reaches 4532. Only four mixing tests are needed per interval.

Lean 内核验证七组右端严格排除和左端费用，并证明其覆盖所需整数区间。

Lean checks the seven groups of right-end exclusions and left-end costs and proves coverage of the required integers.

[中文稿](../795/ZH.md) · [English](../795/EN.md) · [中文 PDF](../795/ZH.pdf) · [English PDF](../795/EN.pdf) · [Lean](../795/P795.lean) · [Build](../795/build.log) · [Checks](../795/check.log) · [Pages](../795/visual.log) · [Replay](../795/proof.zip) · [SHA256](../795/SHA256SUMS)

### 796　四级度数费用与修正端点

**Four degree levels and corrected endpoints**

在全偶分支，把异常度的四个尾部合并为每点一项费用。高度修正端点还可额外收取六个单位。

In the all-even branch four tails of the departure degree become a single cost per vertex. Each corrected high vertex incurs six additional units.

Lean 证明任意自然数度数和副本重数下的分段不等式。第679、689篇提供图论输入。

Lean proves the piecewise inequality for arbitrary natural degrees and multiplicities. Studies 679 and 689 supply the graph inputs.

[中文稿](../796/ZH.md) · [English](../796/EN.md) · [中文 PDF](../796/ZH.pdf) · [English PDF](../796/EN.pdf) · [Lean](../796/P796.lean) · [Build](../796/build.log) · [Checks](../796/check.log) · [Pages](../796/visual.log) · [Replay](../796/proof.zip) · [SHA256](../796/SHA256SUMS)

### 797　无修正且全偶时的454副本界

**A floor of 454 copies for uncorrected even tables**

全偶时五倍副本数加二倍修正数至少2266。若无修正，至少454个彼得森副本。

For even tables five times the copy count plus twice the correction count reaches 2266. With no corrections this gives at least 454 Petersen copies.

Lean 核验总量合并、整数取整以及接近下界时的集中度限制。

Lean verifies aggregation, rounding and the concentration constraint near equality.

[中文稿](../797/ZH.md) · [English](../797/EN.md) · [中文 PDF](../797/ZH.pdf) · [English PDF](../797/EN.pdf) · [Lean](../797/P797.lean) · [Build](../797/build.log) · [Checks](../797/check.log) · [Pages](../797/visual.log) · [Replay](../797/proof.zip) · [SHA256](../797/SHA256SUMS)

### 798　无序分离三元组与修正的抵消

**Unordered separated triples and cancellation**

将每张表上的修正拆成无序三元组的共同贡献。得到带偶数余量的绝对值和奇支撑双重计数。

Each correction decomposes into shared contributions from unordered triples. Both the absolute and odd support counts have even residual terms.

Lean 对任意整数列表证明绝对值和奇性损失均为非负偶数，并合并三重计数。运输的共轭关系在正文。

Lean proves nonnegative even losses for arbitrary integer lists and combines triple counting. The transport conjugacy is explained in the text.

[中文稿](../798/ZH.md) · [English](../798/EN.md) · [中文 PDF](../798/ZH.pdf) · [English PDF](../798/EN.pdf) · [Lean](../798/P798.lean) · [Build](../798/build.log) · [Checks](../798/check.log) · [Pages](../798/visual.log) · [Replay](../798/proof.zip) · [SHA256](../798/SHA256SUMS)

### 799　零副本对分离三元组的最低要求

**Minimum triple requirements in the absence of copies**

若没有副本，正奇表分支至少有404个奇权三元组，全偶分支的三元组绝对总量至少1486。

With no copies the positive odd branch requires at least 404 odd-weight triples. The even branch requires absolute triple mass at least 1486.

Lean 证明两类余量公式、整数取整及临界情形的必要条件。

Lean checks the two residual bounds, rounding and necessary conditions at the thresholds.

[中文稿](../799/ZH.md) · [English](../799/EN.md) · [中文 PDF](../799/ZH.pdf) · [English PDF](../799/EN.pdf) · [Lean](../799/P799.lean) · [Build](../799/build.log) · [Checks](../799/check.log) · [Pages](../799/visual.log) · [Replay](../799/proof.zip) · [SHA256](../799/SHA256SUMS)

### 800　彼得森计数的1208界与两类零副本障碍

**A 1208 bound for Petersen counting and two zero-copy obstructions**

在假设的57度直径二摩尔图中，三十倍彼得森副本数加非零修正数至少1208。无修正时至少126个副本，若又全偶则至少454个。零副本仍有两类未排除的必要条件。

In a hypothetical Moore graph of degree 57 and diameter two, thirty times the Petersen count plus the number of nonzero corrections reaches 1208. Without corrections there are at least 126 copies, rising to 454 for even tables. Two necessary regimes for zero copies remain open.

Lean 从表级与分支不等式推出合并结论。合订包的 Series.lean 继续向前连接逐表求和、秩、删点与有限排除。图到这些输入的完整归约仍在正文及前序工作稿。

Lean deduces the joint conclusion from table and branch inequalities. Series.lean in the collection links table sums, rank, peeling and finite exclusion. The full reduction from the host to these inputs remains in the papers and preceding studies.

[中文稿](../800/ZH.md) · [English](../800/EN.md) · [中文 PDF](../800/ZH.pdf) · [English PDF](../800/EN.pdf) · [Lean](../800/P800.lean) · [Build](../800/build.log) · [Checks](../800/check.log) · [Pages](../800/visual.log) · [Replay](../800/proof.zip) · [SHA256](../800/SHA256SUMS)
