# 57度摩尔图中的彼得森计数 · Studies 801–850

Zijia Zhang · 2026-12-29 · ChatGPT 协助研究与写作 · AI-assisted working papers · 未经同行评审

[项目首页](../../README.md) · [第850篇](../../papers/850.md) · [中文合订本](Moore-801-850-ZH.pdf) · [English volume](Moore-801-850-EN.pdf) · [完整复现包](Moore-801-850-Verified.zip) · [SHA-256](SHA256SUMS)

## 先读第850篇

假设存在参数为 (3250,57,0,1) 的简单图。P 按顶点集计诱导彼得森副本。每条非边有一张表，e 为3080个分离运输中的偶置换数，T 为置换分解中二循环的总数。d、m 分别计修正 T−e 非零、为奇的表。b、B 分别计 e 偏离1540、为奇的表。H 是奇表图，D 是原图邻接乘 H 在原图边上的模二读数。

每张表经过的副本数 p 满足 p+T=1540。将 p 加非零修正指示量再减偏离指示量，得到逐表非负损失。合计为 L，故 30P+d=b+L。下表依条件比较这两批工作稿。

| 条件 | 第800篇 | 第850篇 |
|---|---|---|
| 全部情形 | 30P+d ≥ 1208+L | **30P+d ≥ 1296+L** |
| B > 0 | 30P+m ≥ B ≥ 1208 | 30P+m ≥ B ≥ 1296 |
| D 不对称 | B ≥ 1660，m ≥ 1624 | B ≥ 1668，m ≥ 1624 |
| B > 0 且 D 为零 | P+m ≥ 126，B ≥ 1858 | P+m ≥ 142，B ≥ 1858 |
| B = 0 | b ≥ 2229，5P+2d ≥ 2266 | 沿用前一批的界 |
| d = 0 | P ≥ 126 | **P ≥ 142**，若又全偶则仍为454 |
| P = 0 且 B > 0 | 奇权三元组数 F ≥ 404 | F ≥ 432，等号时 H 由432个无重边三角形分解 |

**剩余问题**　若 P 为零，则 m=B 且 d=b。除了上表最后一行，还须处理 B 为零而 d 至少2229的情形。该分支无序三元组绝对权之和至少1486。两支均未排除，尚未证明无条件的彼得森正下界，也没有判定宿主图存在性。

## Results and reading order

Read Study 850 first. In a hypothetical simple graph with parameters (3250,57,0,1), P counts induced Petersen vertex sets. For each nonedge, e counts even transports and T counts transpositions in cycle decompositions. Of the d nonzero corrections T−e, m are odd. Let B count odd e. The combined inequality is 30P+d ≥ 1296+L with nonnegative loss L. With zero corrections P reaches 142, rising to 454 if B also vanishes. If P is zero, either at least 432 separated triples have odd weight or B vanishes and absolute weight reaches 1486. Neither alternative has been excluded.

| 分部 | 证明路线 | Proof route |
|---|---|---|
| I · 801–810 | 单个副本三十条非边的模二表示最短为二十项 | Minimum abstract triple representation for one copy |
| II · 811–820 | 重叠费用、孪生类和短支撑 | Overlaps, twins and small supports |
| III · 821–830 | 根费用、两区定价和方向总度322 | Joint prices and the bound of 322 under the small-support hypothesis |
| IV · 831–840 | 共同覆盖矛盾、三种不对称割 | Common cover contradiction and asymmetric cut lengths |
| V · 841–850 | 五圈、远点恢复、142界与零副本检验 | Pentagons, remote sets and zero-copy tests |

## 验证范围 · Formal scope

[Series.lean](Series.lean) · [联合编译记录](Series.log) · [逐篇记录及哈希](verification.json) · [全量重放日志](replay_all.log)

各篇共 88 条 theorem 声明，含辅助引理。合订本使用 Lean 4.19.0 与 Std，将各篇合并，并新增以下连接。每篇末尾说明了该篇 Lean 核验的确切范围。

- **Bridge.Table** assumes the local identity. List induction proves the loss formula, odd support inequalities and coincidence of supports at zero copies. Identifying these tables with the host graph and deriving the incidence count require graph arguments.
- **Bridge.DirectionData** specifies grouped prices, paths, mixing and cover implications. **Bridge.exclude** applies S826, S828, S829 and S830 to rule out those data for a positive odd support of degree sum at most 2588. S825 and S827 check local grids separately. The translation to aggregate hypotheses and the common-cover rigidity argument remain in the text.
- **Bridge.Support** records bounds by support interval. The reduction from host geometry to these cases, including the pentagon and hexagon arguments, is partly on paper. The previous all-even estimates are imported as hypotheses.
- **Bridge.finalBound** and **Bridge.zeroTest** require **Bridge.Inputs**. They do not prove every input from a definition of strongly regular graphs. The abstract boundary minimum in Study 805 likewise does not imply that arbitrary triple weights can be realized by transports.

各篇组成同一条推导，包含短引理与计算札记。篇数及声明数不代表独立研究成果数量。These are linked working papers of varying lengths, without a priority claim or peer review.

## 复现 · Reproduction

解压完整复现包，在该目录中执行以下命令。Lean 4.19.0 使用 Std。重建页面使用 Python 3.12、PyMuPDF 1.26.6 与 Pillow 13.0.0。

```sh
PAGES=1 sh replay_all.sh
python bind_volumes.py
```

The first command checks the manifest, recompiles Series.lean, extracts each proof.zip in a fresh directory, reruns its calculations and compares the delivered PDFs and page hashes. Omit PAGES=1 to skip rendering. The second command makes navigable collected volumes and rechecks every imported page. Each individual proof.zip also works on its own via sh replay.sh. The four page counts per item are Chinese body and total, then English body and total. Rendering depends on the stated environment.

## 前序依据 · Earlier studies

本次重放只覆盖第801至850篇。前序工作稿按下列固定版本查阅。 Earlier papers are referenced at this pinned revision.

[443](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/fa02f7011b74dae6448c7470f8c2a401880f64b1/papers/443.md) · [621](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/fa02f7011b74dae6448c7470f8c2a401880f64b1/papers/621.md) · [639](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/fa02f7011b74dae6448c7470f8c2a401880f64b1/papers/639.md) · [647](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/fa02f7011b74dae6448c7470f8c2a401880f64b1/papers/647.md) · [648](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/fa02f7011b74dae6448c7470f8c2a401880f64b1/papers/648.md) · [651](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/fa02f7011b74dae6448c7470f8c2a401880f64b1/papers/651.md) · [655](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/fa02f7011b74dae6448c7470f8c2a401880f64b1/papers/655.md) · [656](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/fa02f7011b74dae6448c7470f8c2a401880f64b1/papers/656.md) · [660](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/fa02f7011b74dae6448c7470f8c2a401880f64b1/papers/660.md) · [665](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/fa02f7011b74dae6448c7470f8c2a401880f64b1/papers/665.md) · [679](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/fa02f7011b74dae6448c7470f8c2a401880f64b1/papers/679.md) · [680](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/fa02f7011b74dae6448c7470f8c2a401880f64b1/papers/680.md) · [696](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/fa02f7011b74dae6448c7470f8c2a401880f64b1/papers/696.md) · [698](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/fa02f7011b74dae6448c7470f8c2a401880f64b1/papers/698.md) · [699](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/fa02f7011b74dae6448c7470f8c2a401880f64b1/papers/699.md) · [711](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/fa02f7011b74dae6448c7470f8c2a401880f64b1/papers/711.md) · [729](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/fa02f7011b74dae6448c7470f8c2a401880f64b1/papers/729.md) · [730](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/fa02f7011b74dae6448c7470f8c2a401880f64b1/papers/730.md) · [746](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/fa02f7011b74dae6448c7470f8c2a401880f64b1/papers/746.md) · [747](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/fa02f7011b74dae6448c7470f8c2a401880f64b1/papers/747.md) · [749](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/fa02f7011b74dae6448c7470f8c2a401880f64b1/papers/749.md) · [751](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/fa02f7011b74dae6448c7470f8c2a401880f64b1/papers/751.md) · [752](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/fa02f7011b74dae6448c7470f8c2a401880f64b1/papers/752.md) · [753](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/fa02f7011b74dae6448c7470f8c2a401880f64b1/papers/753.md) · [755](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/fa02f7011b74dae6448c7470f8c2a401880f64b1/papers/755.md) · [756](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/fa02f7011b74dae6448c7470f8c2a401880f64b1/papers/756.md) · [758](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/fa02f7011b74dae6448c7470f8c2a401880f64b1/papers/758.md) · [759](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/fa02f7011b74dae6448c7470f8c2a401880f64b1/papers/759.md) · [763](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/fa02f7011b74dae6448c7470f8c2a401880f64b1/papers/763.md) · [771](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/fa02f7011b74dae6448c7470f8c2a401880f64b1/papers/771.md) · [772](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/fa02f7011b74dae6448c7470f8c2a401880f64b1/papers/772.md) · [773](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/fa02f7011b74dae6448c7470f8c2a401880f64b1/papers/773.md) · [774](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/fa02f7011b74dae6448c7470f8c2a401880f64b1/papers/774.md) · [775](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/fa02f7011b74dae6448c7470f8c2a401880f64b1/papers/775.md) · [776](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/fa02f7011b74dae6448c7470f8c2a401880f64b1/papers/776.md) · [777](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/fa02f7011b74dae6448c7470f8c2a401880f64b1/papers/777.md) · [779](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/fa02f7011b74dae6448c7470f8c2a401880f64b1/papers/779.md) · [791](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/fa02f7011b74dae6448c7470f8c2a401880f64b1/papers/791.md) · [797](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/fa02f7011b74dae6448c7470f8c2a401880f64b1/papers/797.md) · [798](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/fa02f7011b74dae6448c7470f8c2a401880f64b1/papers/798.md) · [799](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/fa02f7011b74dae6448c7470f8c2a401880f64b1/papers/799.md) · [800](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/fa02f7011b74dae6448c7470f8c2a401880f64b1/papers/800.md)

## 分篇目录 · Individual papers

## I　单个彼得森副本的三元组表示 · I   Triple representations of one Petersen copy

### 801　从逐表修正到分离三元组的边界

**From table corrections to boundaries of separated triples**

把奇修正图写成分离三元组的模二边界。对每一个点集的割，给出含抵消余量的局部公式，副本重数的影响可逐项扣除。

The odd correction graph is a binary boundary of separated triples. A cut formula retains the exact cancellations and isolates the contribution from copy multiplicities.

Lean 对任意次数列验证折叠及割公式的整数推论。匹配复合及副本计数沿用修订第621篇和第798篇。

Lean verifies parity aggregation on lists and the integer cut implications. Transport composition and copy counting use revised Study 621 and Study 798.

[中文稿](../801/ZH.md) · [English](../801/EN.md) · [中文 PDF](../801/ZH.pdf) · [English PDF](../801/EN.pdf) · [Lean](../801/P801.lean) · [Build](../801/build.log) · [Checks](../801/check.log) · [Pages](../801/visual.log) · [Replay](../801/proof.zip) · [SHA256](../801/SHA256SUMS)

### 802　彼得森副本内允许的三元组

**Admissible triples inside a Petersen copy**

一个诱导彼得森副本的30条非边分成五个四点完全图。内部分离三元组恰为五个完全图中各四个面。

The thirty nonedges inside an induced Petersen copy partition into five complete graphs of order four. The separated triples inside are precisely their twenty triangular faces.

Lean 用十个标号的位掩码验证每条非边的唯一星及独立三元组的分类。宿主唯一中心给出嵌入解释。

Lean uses masks on ten labels to check unique stars and classify independent triples. The host interpretation uses uniqueness of a common neighbor.

[中文稿](../802/ZH.md) · [English](../802/EN.md) · [中文 PDF](../802/ZH.pdf) · [English PDF](../802/EN.pdf) · [Lean](../802/P802.lean) · [Build](../802/build.log) · [Checks](../802/check.log) · [Pages](../802/visual.log) · [Replay](../802/proof.zip) · [SHA256](../802/SHA256SUMS)

### 803　四点星的精确代价函数

**The exact cost function on a four-point star**

对星内任意六位需求，最少内部面数与剩余单边数之和等于不选面、选一个面、选两个面的最小值。给出只读交数的公式。

For any six-bit demand on a star the minimum number of internal faces plus residual single edges can be found with zero, one or two faces. An intersection formula suffices.

Lean 检查六十四种需求和十六种选择的互补性与截断。

Lean checks complementarity and truncation for 64 demands and 16 selections.

[中文稿](../803/ZH.md) · [English](../803/EN.md) · [中文 PDF](../803/ZH.pdf) · [English PDF](../803/EN.pdf) · [Lean](../803/P803.lean) · [Build](../803/build.log) · [Checks](../803/check.log) · [Pages](../803/visual.log) · [Replay](../803/proof.zip) · [SHA256](../803/SHA256SUMS)

### 804　把局部最优同时提升到全图

**Realizing all five local optima simultaneously**

给定支撑在一个彼得森副本非边上的偶度图，分离三元组的最小表示长度恰为五个局部费用之和。上界构造只需一个外点。

For an even-degree graph supported on the nonedges of a Petersen copy, the minimum separated-triple representation length equals the sum of five local costs. One external vertex suffices for attainment.

Lean 核验局部奇位恢复、偶度保持和外点容量。构造在正文，程序检查七度图的外点数并在另加独立顶点的局部模型上执行。

Lean checks local parity restoration, degree preservation and apex availability. The text gives the construction and the program checks the degree-seven obstruction and uses an extra isolated apex for the local test.

[中文稿](../804/ZH.md) · [English](../804/EN.md) · [中文 PDF](../804/ZH.pdf) · [English PDF](../804/EN.pdf) · [Lean](../804/P804.lean) · [Build](../804/build.log) · [Checks](../804/check.log) · [Pages](../804/visual.log) · [Replay](../804/proof.zip) · [SHA256](../804/SHA256SUMS)

### 805　三十条非边的最短表示恰需二十项

**Exactly twenty triples for the thirty nonedges**

在假设的57度宿主中，彼得森副本非边集的最短分离三元组表示长度恰为20。任意表示至少十项只含两个副本点。

In the hypothetical degree-57 host the nonedges of a Petersen copy have separated filling length exactly twenty. Every representation uses at least ten triples with exactly two vertices in the copy.

Lean 证明五个局部预算的累加和等号分类。可达性使用第804篇。

Lean proves aggregation of the five local budgets and classifies equality. Attainment uses Study 804.

[中文稿](../805/ZH.md) · [English](../805/EN.md) · [中文 PDF](../805/ZH.pdf) · [English PDF](../805/EN.pdf) · [Lean](../805/P805.lean) · [Build](../805/build.log) · [Checks](../805/check.log) · [Pages](../805/visual.log) · [Replay](../805/proof.zip) · [SHA256](../805/SHA256SUMS)

### 806　最短表示的内部选法与剩余图

**Internal choices and residual graphs in shortest fillings**

固定标号后有十万种最优内部选择，恰产生16807张不同剩余图。给出两种计数的二元分布。

There are 100000 optimal internal choices on fixed labels, producing exactly 16807 different residual graphs. The two counts have distinct distributions.

Lean 检查局部计数及五次乘积。程序按实际边集枚举全部选择。

Lean checks the local counts and fifth powers. The program enumerates all choices as actual edge sets.

[中文稿](../806/ZH.md) · [English](../806/EN.md) · [中文 PDF](../806/ZH.pdf) · [English PDF](../806/EN.pdf) · [Lean](../806/P806.lean) · [Build](../806/build.log) · [Checks](../806/check.log) · [Pages](../806/visual.log) · [Replay](../806/proof.zip) · [SHA256](../806/SHA256SUMS)

### 807　最优外点分配的偶度分解

**Even subgraphs classify optimal apex assignments**

固定最优内部选择后，最短表示与一种受限制的边着色一一对应。每种颜色诱导一个偶度图，且有精确的可用性判别。

For fixed optimal faces shortest fillings correspond to constrained edge colorings. Each color induces an even graph and has an exact eligibility test.

Lean 从残余计数推出无重复，并检查颜色数上限。逐边的双射在正文。

Lean derives absence of repetitions and a color cap from residual counts. The edgewise bijection is in the text.

[中文稿](../807/ZH.md) · [English](../807/EN.md) · [中文 PDF](../807/ZH.pdf) · [English PDF](../807/EN.pdf) · [Lean](../807/P807.lean) · [Build](../807/build.log) · [Checks](../807/check.log) · [Pages](../807/visual.log) · [Replay](../807/proof.zip) · [SHA256](../807/SHA256SUMS)

### 808　五种外点颜色为何不可能

**Why five apex colors cannot occur**

最短表示至多使用四个外点。第五种颜色会迫使五元标签上出现无不动点的对合。

A shortest representation uses at most four exterior vertices. A fifth color would force a fixed-point-free involution on five labels.

Lean 检查极端边数和五点对合的矛盾，程序独立枚举全部指派。

Lean checks the extremal size and the involution contradiction. The program enumerates all assignments independently.

[中文稿](../808/ZH.md) · [English](../808/EN.md) · [中文 PDF](../808/ZH.pdf) · [English PDF](../808/EN.pdf) · [Lean](../808/P808.lean) · [Build](../808/build.log) · [Checks](../808/check.log) · [Pages](../808/visual.log) · [Replay](../808/proof.zip) · [SHA256](../808/SHA256SUMS)

### 809　全部剩余图的最大颜色数

**Maximum colors for every residual graph**

允许不同外点时，最优表示的最大颜色数等于剩余图可分解的最多简单圈数。对16807种图作无同构约化的穷举。

The largest number of apices in an optimal filling equals the maximum number of simple cycles partitioning the residual graph. We enumerate all 16807 graphs without identifying isomorphic cases.

Lean 验证圈长度的加总界。完整分布由 Python 的递归穷举给出。

Lean verifies the sum bound for cycle lengths. Python recursion computes the complete distribution.

[中文稿](../809/ZH.md) · [English](../809/EN.md) · [中文 PDF](../809/ZH.pdf) · [English PDF](../809/EN.pdf) · [Lean](../809/P809.lean) · [Build](../809/build.log) · [Checks](../809/check.log) · [Pages](../809/visual.log) · [Replay](../809/proof.zip) · [SHA256](../809/SHA256SUMS)

### 810　四个外点的显式实现与精确延拓数

**Four apices and an exact extension count**

展示一个十二边剩余图。固定其内部面选择后，所有最短表示恰有3024的四次方种，且可以用满四个外点。

For an explicit twelve-edge residual graph and fixed internal faces there are exactly 3024 to the fourth power shortest completions. Four distinct apices are attainable.

Lean 检查颜色容量与按颜色数的分拆。程序验证三角形及可用点分类。

Lean checks color capacity and a partition by number of colors. The program verifies the triangles and apex classes.

[中文稿](../810/ZH.md) · [English](../810/EN.md) · [中文 PDF](../810/ZH.pdf) · [English PDF](../810/EN.pdf) · [Lean](../810/P810.lean) · [Build](../810/build.log) · [Checks](../810/check.log) · [Pages](../810/visual.log) · [Replay](../810/proof.zip) · [SHA256](../810/SHA256SUMS)

## II　副本重叠与奇修正 · II   Overlaps and odd corrections

### 811　任意副本族的奇偶误差界

**Parity errors for an arbitrary family of copies**

把修正的奇权族转换成表示奇表图的分离三元组族，或者沿相反方向转换。两种最短长度相差至多二十倍副本数。

One can convert an odd correction filling into an odd-table filling and conversely. The two minimum lengths differ by at most twenty times the copy count.

Lean 核对模二转换与最短长度的两侧比较。实际构造调用第805篇。

Lean checks parity conversion and both length comparisons. Construction uses Study 805.

[中文稿](../811/ZH.md) · [English](../811/EN.md) · [中文 PDF](../811/ZH.pdf) · [English PDF](../811/EN.pdf) · [Lean](../811/P811.lean) · [Build](../811/build.log) · [Checks](../811/check.log) · [Pages](../811/visual.log) · [Replay](../811/proof.zip) · [SHA256](../811/SHA256SUMS)

### 812　缺边扰动下的局部稳定性

**Local stability under missing demands**

副本内相对完全需求少 r 条边时，至少需要二十减 r 个接触两个或三个副本点的三元组。另有十减 r 的纯外接下界。

If r edges are missing from full demand inside a copy, at least twenty less r triples meet it in two or three vertices. At least ten less r meet it in exactly two.

Lean 证明每星的扰动收费及五项求和。程序检验最坏缺边位置。

Lean proves the perturbed star charge and aggregation. Computations check worst placements.

[中文稿](../812/ZH.md) · [English](../812/EN.md) · [中文 PDF](../812/ZH.pdf) · [English PDF](../812/EN.pdf) · [Lean](../812/P812.lean) · [Build](../812/build.log) · [Checks](../812/check.log) · [Pages](../812/visual.log) · [Replay](../812/proof.zip) · [SHA256](../812/SHA256SUMS)

### 813　不重复非边的副本族与共享三元组

**Copies with disjoint nonedge sets and shared triples**

若选中的副本没有共同非边，奇权三元组的外部贡献最多共享三次。保留共享次数得到带精确余量的打包界。

Among copies sharing no nonedge, exterior contributions from an odd-weight triple can be shared at most three times. Counting shared uses yields a packing bound with slack.

Lean 检验多重计费的消元及取整。共享上限使用非边不交。

Lean verifies elimination and rounding of repeated charges. Disjoint nonedge sets give the sharing cap.

[中文稿](../813/ZH.md) · [English](../813/EN.md) · [中文 PDF](../813/ZH.pdf) · [English PDF](../813/EN.pdf) · [Lean](../813/P813.lean) · [Build](../813/build.log) · [Checks](../813/check.log) · [Pages](../813/visual.log) · [Replay](../813/proof.zip) · [SHA256](../813/SHA256SUMS)

### 814　分离三元组唯一确定所在的彼得森副本

**A separated triple determines its Petersen copy**

两个不同的诱导彼得森副本不能同时包含一个分离三元组。它们至多共享五条非边，达到五条时交集是五圈。

Distinct induced Petersen copies cannot both contain a separated triple. They share at most five nonedges and equality forces a pentagon.

Lean 在固定标号上从一组三点递推闭包。全部交集类型另由程序穷举和正文分类。

Lean propagates closure from a labeled triple. The full intersection types are classified in the text and enumerated by code.

[中文稿](../814/ZH.md) · [English](../814/EN.md) · [中文 PDF](../814/ZH.pdf) · [English PDF](../814/EN.pdf) · [Lean](../814/P814.lean) · [Build](../814/build.log) · [Checks](../814/check.log) · [Pages](../814/visual.log) · [Replay](../814/proof.zip) · [SHA256](../814/SHA256SUMS)

### 815　有重叠时的奇权总量与内部面

**Odd weights and internal faces with overlapping copies**

允许任意重叠，记 I 为落在某个副本内的奇权三元组数，E 为副本非边的重复次数。则二十倍副本数加二倍 I 不超过三倍奇权数加奇表数加二倍 E。

Allow arbitrary overlaps. Let I count odd triples inside a copy and E count repeated copy nonedges. Twenty times the copy count plus twice I is at most three times the odd triple count plus the odd table count and twice E.

Lean 核验重复项上界、三元组支出和与总损失的联立推论。

Lean verifies the repeat allowance, triple budget and combination with aggregate loss.

[中文稿](../815/ZH.md) · [English](../815/EN.md) · [中文 PDF](../815/ZH.pdf) · [English PDF](../815/EN.pdf) · [Lean](../815/P815.lean) · [Build](../815/build.log) · [Checks](../815/check.log) · [Pages](../815/visual.log) · [Replay](../815/proof.zip) · [SHA256](../815/SHA256SUMS)

### 816　由外部二重接触强制大孪生类

**Exterior double contacts force a large twin class**

方向全零时，奇表活动集外的二重接触给出最大孪生类大小的二阶下界。内部中心越多，强制相同的行越多。

With zero directions, exterior double contacts give a second-moment lower bound on the largest class of equal active rows. Internal centres increase the required number of row coincidences.

Lean 验证接触次数不等式和两次总量消元。孪生行识别沿用第648篇。

Lean checks the multiplicity inequality and two eliminations. Twin identification uses Study 648.

[中文稿](../816/ZH.md) · [English](../816/EN.md) · [中文 PDF](../816/ZH.pdf) · [English PDF](../816/EN.pdf) · [Lean](../816/P816.lean) · [Build](../816/build.log) · [Checks](../816/check.log) · [Pages](../816/visual.log) · [Replay](../816/proof.zip) · [SHA256](../816/SHA256SUMS)

### 817　孪生完全二部图的中心排斥

**Centre exclusion for a complete bipartite twin cut**

若所有活动行重至少58，则孪生类及其奇表邻域同时不能为两者之间的奇表提供中心。由每个中心三角形的割容量得到新费用。

If every active row has weight at least 58, neither a twin class nor its odd neighborhood can centre an odd edge between them. The triangle cut capacity gives a new charge.

Lean 证明三角割容量并由中心关联记录推出孪生类上限。

Lean proves the triangle cut capacity and deduces the twin cap from centre incidences.

[中文稿](../817/ZH.md) · [English](../817/EN.md) · [中文 PDF](../817/ZH.pdf) · [English PDF](../817/EN.pdf) · [Lean](../817/P817.lean) · [Build](../817/build.log) · [Checks](../817/check.log) · [Pages](../817/visual.log) · [Replay](../817/proof.zip) · [SHA256](../817/SHA256SUMS)

### 818　全重列的孪生矛盾

**A twin contradiction for all heavy rows**

方向为零且每个活动列至少58重时，彼得森副本数加奇修正表数至少142。

With zero directions and every active column of weight at least 58, the copy count plus the number of odd corrections reaches 142.

Lean 从支撑、中心、二阶接触和孪生割约束直接推导矛盾。

Lean derives contradiction from support, centre, second-moment and twin cut constraints.

[中文稿](../818/ZH.md) · [English](../818/EN.md) · [中文 PDF](../818/ZH.pdf) · [English PDF](../818/EN.pdf) · [Lean](../818/P818.lean) · [Build](../818/build.log) · [Checks](../818/check.log) · [Pages](../818/visual.log) · [Replay](../818/proof.zip) · [SHA256](../818/SHA256SUMS)

### 819　二重列需要一个额外的活动邻点

**A weight-two row needs an extra active neighbor**

零方向且所有二重列共享两个伙伴时，除两个伙伴及其外围邻点外，每个二重列还须占两个位置。

With zero directions and a common partner pair for all weight-two rows, each such row requires two positions outside the partners and their outer neighborhoods.

Lean 检验投影读数和单射后的基数不等式。几何上的不交性在正文。

Lean checks the projection reading and the post-injection cardinality inequality. Geometric disjointness is shown in the text.

[中文稿](../819/ZH.md) · [English](../819/EN.md) · [中文 PDF](../819/ZH.pdf) · [English PDF](../819/EN.pdf) · [Lean](../819/P819.lean) · [Build](../819/build.log) · [Checks](../819/check.log) · [Pages](../819/visual.log) · [Replay](../819/proof.zip) · [SHA256](../819/SHA256SUMS)

### 820　不足165个活动点的142界

**A bound of 142 below 165 active vertices**

若奇表支撑非空、方向为零且支撑小于165，则副本数与奇修正数之和至少142。

Positive odd support of size below 165 with zero directions requires at least 142 copies plus odd corrections.

Lean 核验二重列分支的整数消元。无二重列时用第818篇。

Lean checks integer elimination in the weight-two case. Study 818 covers the absence of such rows.

[中文稿](../820/ZH.md) · [English](../820/EN.md) · [中文 PDF](../820/ZH.pdf) · [English PDF](../820/EN.pdf) · [Lean](../820/P820.lean) · [Build](../820/build.log) · [Checks](../820/check.log) · [Pages](../820/visual.log) · [Replay](../820/proof.zip) · [SHA256](../820/SHA256SUMS)

## III　对称方向的总度与投影 · III   Symmetric directions and projections

### 821　奇表度与方向度的联合行费用

**A joint row charge for odd and directed degrees**

对称方向下，邻点处的投影若非零，两类邻域度数及本点奇表度的总费用至少114。若投影为零仍可区分两种情况。

With symmetric directions, a nonzero projection costs at least 114 in two neighborhood degree sums and one vertex degree. A zero projection still splits into two types.

Lean 从行重条件证明三种价格。投影及最小支撑条件引用第647、711、751至755篇。

Lean derives the three prices from weight conditions. Projection and minimum support use Studies 647, 711 and 751 to 755.

[中文稿](../821/ZH.md) · [English](../821/EN.md) · [中文 PDF](../821/ZH.pdf) · [English PDF](../821/EN.pdf) · [Lean](../821/P821.lean) · [Build](../821/build.log) · [Checks](../821/check.log) · [Pages](../821/visual.log) · [Replay](../821/proof.zip) · [SHA256](../821/SHA256SUMS)

### 822　根上的双预算与遗漏的邻域项

**Two root budgets and an unused neighborhood term**

将联合行费用在57个邻点上相加，得到与第756篇同时成立的根不等式。保留一个非负邻域项可追踪等号。

Summing the joint row charge over 57 neighbors yields a root inequality alongside Study 756. A nonnegative neighborhood term tracks equality.

Lean 由各类行的总费用及二步矩推出联合预算。

Lean derives the combined budget from class charges and the two-step identity.

[中文稿](../822/ZH.md) · [English](../822/EN.md) · [中文 PDF](../822/ZH.pdf) · [English PDF](../822/EN.pdf) · [Lean](../822/P822.lean) · [Build](../822/build.log) · [Checks](../822/check.log) · [Pages](../822/visual.log) · [Replay](../822/proof.zip) · [SHA256](../822/SHA256SUMS)

### 823　对称方向的两区定价原理

**Pricing symmetric directions in two regions**

按方向度是否达到六划分顶点。局部费用的两条直线与原图混合估计共同给出方向总度上界。

Split at direction degree six. Two linear local prices together with host mixing control the total direction degree.

Lean 证明一般整数消元式及单独的混合替换。复制守恒见第763篇。

Lean proves the general integer elimination and mixing substitution. Replication conservation is in Study 763.

[中文稿](../823/ZH.md) · [English](../823/EN.md) · [中文 PDF](../823/ZH.pdf) · [English PDF](../823/EN.pdf) · [Lean](../823/P823.lean) · [Build](../823/build.log) · [Checks](../823/check.log) · [Pages](../823/visual.log) · [Replay](../823/proof.zip) · [SHA256](../823/SHA256SUMS)

### 824　两价不等式的整数反演

**Inverting a two-price inequality over integers**

将根的不等式变成零行数的下界。反演仅保留必要条件，明确区分原价、折扣和不可能情形。

Invert a root inequality into a lower bound on zero rows. This necessary test distinguishes the base price, a possible discount and outright impossibility.

Lean 对任意自然数证明带截断减法的反演，包含零分母分支。

Lean proves inversion for arbitrary natural prices including truncated subtraction and zero denominator.

[中文稿](../824/ZH.md) · [English](../824/EN.md) · [中文 PDF](../824/ZH.pdf) · [English PDF](../824/EN.pdf) · [Lean](../824/P824.lean) · [Build](../824/build.log) · [Checks](../824/check.log) · [Pages](../824/visual.log) · [Replay](../824/proof.zip) · [SHA256](../824/SHA256SUMS)

### 825　从局部可行域提取三组线性下界

**Three linear bounds from the local feasible region**

假设奇表总度至多2588。核验三种方向预算下的逐点单价，其中方向度二和四统一按十二倍计。

Under an odd degree sum at most 2588 we certify three pointwise prices. Direction degrees two and four always cost at least twelve times their value.

Lean 内核在有限度数网格上验证线性下界。反演正确性见第824篇。程序直接试遍零行数。

Lean checks the linear floors on a finite grid. Study 824 verifies inversion. The program instead searches all zero counts directly.

[中文稿](../825/ZH.md) · [English](../825/EN.md) · [中文 PDF](../825/ZH.pdf) · [English PDF](../825/EN.pdf) · [Lean](../825/P825.lean) · [Build](../825/build.log) · [Checks](../825/check.log) · [Pages](../825/visual.log) · [Replay](../825/proof.zip) · [SHA256](../825/SHA256SUMS)

### 826　方向总度的三次收紧

**Three successive bounds on the direction degree sum**

当 D 对称且 R 至多2588时，方向总度 T 至多466。每一步的局部前提由上一步产生。

For symmetric D and R at most 2588 the direction degree sum T is at most 466. Each round supplies the next local hypothesis.

Lean 由分段定价的总量与一次谱混合逐步导出三个上限。

Lean derives the three caps from aggregate prices and one mixing estimate.

[中文稿](../826/ZH.md) · [English](../826/EN.md) · [中文 PDF](../826/ZH.pdf) · [English PDF](../826/EN.pdf) · [Lean](../826/P826.lean) · [Build](../826/build.log) · [Checks](../826/check.log) · [Pages](../826/visual.log) · [Replay](../826/proof.zip) · [SHA256](../826/SHA256SUMS)

### 827　小合度端点的方向排斥

**Exclusion of two small endpoints on a direction edge**

在对称方向且 R 至多2588时，每条方向边至少有一端的合度达到62。还可同时提取两个外端点费用。

With symmetric directions and R at most 2588, each direction edge has an endpoint of combined degree at least 62. Two prices for exterior endpoints come from the same calculation.

Lean 验证反演后的全网格、向上奇数补位及两端矛盾。

Lean checks the entire inverted grid, rounding up to odd weight and the endpoint contradiction.

[中文稿](../827/ZH.md) · [English](../827/EN.md) · [中文 PDF](../827/ZH.pdf) · [English PDF](../827/EN.pdf) · [Lean](../827/P827.lean) · [Build](../827/build.log) · [Checks](../827/check.log) · [Pages](../827/visual.log) · [Replay](../827/proof.zip) · [SHA256](../827/SHA256SUMS)

### 828　两张不交图的高合度集合

**Large combined degrees in two edge-disjoint graphs**

奇表图和对称方向图的高合度点数受到总度的二次限制。两个阈值分别给出33和29的上限。

The number of large combined degrees in the odd and symmetric direction graphs obeys a quadratic constraint. Two thresholds give caps of 33 and 29.

Lean 证明度和消元及两个有限区间的排除。

Lean checks degree elimination and the exclusions on both finite intervals.

[中文稿](../828/ZH.md) · [English](../828/EN.md) · [中文 PDF](../828/ZH.pdf) · [English PDF](../828/EN.pdf) · [Lean](../828/P828.lean) · [Build](../828/build.log) · [Checks](../828/check.log) · [Pages](../828/visual.log) · [Replay](../828/proof.zip) · [SHA256](../828/SHA256SUMS)

### 829　覆盖外的二步容量与分组费用

**Two-step capacity and grouped costs outside a cover**

只在方向度正的点上计费，利用覆盖内的有向边和覆盖外的二阶矩，同时得到三条线性限制。

Pricing only positive direction degrees gives three simultaneous linear constraints using internal directed edges and an exterior second moment.

Lean 从二步容量及分组费用推出三条限制。路径唯一性在正文证明。

Lean derives three restrictions from path capacity and grouped costs. The text proves uniqueness of paths.

[中文稿](../829/ZH.md) · [English](../829/EN.md) · [中文 PDF](../829/ZH.pdf) · [English PDF](../829/EN.pdf) · [Lean](../829/P829.lean) · [Build](../829/build.log) · [Checks](../829/check.log) · [Pages](../829/visual.log) · [Replay](../829/proof.zip) · [SHA256](../829/SHA256SUMS)

### 830　覆盖内外的联合消元

**Elimination across a direction cover**

奇表总度至多2588时，对称方向总度至多322。二者之和因此至多2910。

At odd degree sum at most 2588 the symmetric direction degree sum is at most 322. Their sum is therefore at most 2910.

Lean 消去二阶矩与跨边数，再对34种覆盖规模核验严格界。

Lean eliminates the moment and crossing count and verifies strict bounds for 34 cover sizes.

[中文稿](../830/ZH.md) · [English](../830/EN.md) · [中文 PDF](../830/ZH.pdf) · [English PDF](../830/EN.pdf) · [Lean](../830/P830.lean) · [Build](../830/build.log) · [Checks](../830/check.log) · [Pages](../830/visual.log) · [Replay](../830/proof.zip) · [SHA256](../830/SHA256SUMS)

## IV　共同覆盖与方向割 · IV   Common covers and directed cuts

### 831　用全部零投影行覆盖奇表边

**Covering odd edges using all vanishing projection rows**

在对称方向及 R 至多2588时，合度至少64的点同时覆盖 H 和 D。关键是将零行单射用于 AH 的所有零行。

Under symmetric directions and R at most 2588 the vertices of combined degree at least 64 cover both H and D. The injection now uses every zero row of AH.

Lean 检查三类行的统一价格、低端点的二次下界和高端点的排除。

Lean checks a common price for the three row types, the quadratic estimate for low endpoints and the upper interval exclusion.

[中文稿](../831/ZH.md) · [English](../831/EN.md) · [中文 PDF](../831/ZH.pdf) · [English PDF](../831/EN.pdf) · [Lean](../831/P831.lean) · [Build](../831/build.log) · [Checks](../831/check.log) · [Pages](../831/visual.log) · [Replay](../831/proof.zip) · [SHA256](../831/SHA256SUMS)

### 832　奇表的零或1296二分

**A zero or 1296 dichotomy for odd tables**

对假设的57度摩尔图，只要存在一张奇表，至少有1296张。由此所有情形的三十倍副本数加非零修正数至少1296。

In a hypothetical Moore graph of degree 57 one odd table implies at least 1296. Consequently thirty times the Petersen count plus the number of nonzero corrections reaches 1296 in every case.

Lean 由覆盖上限、刚性、奇偶性和两个旧分支完成推论。图论前提由正文列出的研究提供。

Lean combines the cover cap, rigidity, parity and two earlier branches. The cited studies supply the graph inputs.

[中文稿](../832/ZH.md) · [English](../832/EN.md) · [中文 PDF](../832/ZH.pdf) · [English PDF](../832/EN.pdf) · [Lean](../832/P832.lean) · [Build](../832/build.log) · [Checks](../832/check.log) · [Pages](../832/visual.log) · [Replay](../832/proof.zip) · [SHA256](../832/SHA256SUMS)

### 833　新阈值上的无损分解与近等号

**Lossless decomposition and near equality at the new threshold**

总量取1296时，副本非边逐对不重，奇表恰由这些非边与非零修正表分割。还可定量控制近等号的例外。

At total 1296 the copy nonedges do not repeat. Together with nonzero corrections they partition the odd tables. Near equality also bounds the exceptions.

Lean 验证逐表费用、三种偏差的总量限制及等号时的参数范围。

Lean checks table costs, bounds for three kinds of excess and the equality parameters.

[中文稿](../833/ZH.md) · [English](../833/EN.md) · [中文 PDF](../833/ZH.pdf) · [English PDF](../833/EN.pdf) · [Lean](../833/P833.lean) · [Build](../833/build.log) · [Checks](../833/check.log) · [Pages](../833/visual.log) · [Replay](../833/proof.zip) · [SHA256](../833/SHA256SUMS)

### 834　长割与六十点支撑的局部余量

**Long cuts and local excess on sixty vertices**

不对称方向的较小割侧若至少62点，则割边至少3390条。六十点情形中，每个内点恰好邻接一个超出基准的点。

An asymmetric cut with smaller side at least 62 has at least 3390 edges. At size sixty each interior point sees exactly one point exceeding its baseline.

Lean 验证两项割估计的交接及余量总数关系。

Lean checks the splice of the two cut bounds and the aggregate excess equations.

[中文稿](../834/ZH.md) · [English](../834/EN.md) · [中文 PDF](../834/ZH.pdf) · [English PDF](../834/EN.pdf) · [Lean](../834/P834.lean) · [Build](../834/build.log) · [Checks](../834/check.log) · [Pages](../834/visual.log) · [Replay](../834/proof.zip) · [SHA256](../834/SHA256SUMS)

### 835　六十点割的外部投影与伙伴消失

**Exterior projection and partner exclusion on a sixty-cut**

六十点割若奇表至多1666，所有接触第一层的外点都不能在外部另有奇表伙伴。

On a sixty-cut with at most 1666 odd tables, every exterior point touching the first layer has no exterior odd partner.

Lean 核验两种缺陷参数、投影费用及见证数的冲突。

Lean checks the two defect cases, projection costs and conflicting witness counts.

[中文稿](../835/ZH.md) · [English](../835/EN.md) · [中文 PDF](../835/ZH.pdf) · [English PDF](../835/EN.pdf) · [Lean](../835/P835.lean) · [Build](../835/build.log) · [Checks](../835/check.log) · [Pages](../835/visual.log) · [Replay](../835/proof.zip) · [SHA256](../835/SHA256SUMS)

### 836　六十点割的稠密行差矛盾

**A dense row difference contradiction on sixty vertices**

六十点割迫使奇表至少1668张。证明把外部伙伴消失转成内部几乎全满，再从两个内点行的差构造过短核字。

A sixty-cut requires at least 1668 odd tables. Excluding exterior partners makes internal rows nearly full. Their differences would yield a kernel word that is too short.

Lean 验证例外点删除、行缺额总和与核字下界的矛盾。

Lean checks exceptional point removal, aggregate row deficits and the kernel weight contradiction.

[中文稿](../836/ZH.md) · [English](../836/EN.md) · [中文 PDF](../836/ZH.pdf) · [English PDF](../836/EN.pdf) · [Lean](../836/P836.lean) · [Build](../836/build.log) · [Checks](../836/check.log) · [Pages](../836/visual.log) · [Replay](../836/proof.zip) · [SHA256](../836/SHA256SUMS)

### 837　最短割的三输出消去与例外定价

**Three-output cancellation and exceptions on a shortest cut**

当较小割侧有58点时，设余量为 s，从内向外的方向数为 t。则四倍 t 加十倍 s 至少3248。

For a smaller cut side of size 58, let s be the excess and t the number of outward directions. Four times t plus ten times s reaches 3248.

Lean 核验消去及例外预算的联立推论。程序另枚举小标号集合的实际输出。

Lean checks joint elimination and the exception budget. A separate enumeration computes actual outputs on small label sets.

[中文稿](../837/ZH.md) · [English](../837/EN.md) · [中文 PDF](../837/ZH.pdf) · [English PDF](../837/EN.pdf) · [Lean](../837/P837.lean) · [Build](../837/build.log) · [Checks](../837/check.log) · [Pages](../837/visual.log) · [Replay](../837/proof.zip) · [SHA256](../837/SHA256SUMS)

### 838　二十一重见证的相交限制

**Intersection constraints on twenty-one witnesses**

最短割上若余量至多87，第二层有同层低度伙伴的点至多十四个。单纯计算第三层容量会得到更大的数。

At excess at most 87 on a shortest cut, at most fourteen second-layer points have a small same-layer partner. Counting third-layer capacity alone permits more.

Lean 从见证对数及平方和条件推出规模限制。

Lean derives the size bound from witness pair counts and the sum of squares estimate.

[中文稿](../838/ZH.md) · [English](../838/EN.md) · [中文 PDF](../838/ZH.pdf) · [English PDF](../838/EN.pdf) · [Lean](../838/P838.lean) · [Build](../838/build.log) · [Checks](../838/check.log) · [Pages](../838/visual.log) · [Replay](../838/proof.zip) · [SHA256](../838/SHA256SUMS)

### 839　最短割的1712张奇表界

**A 1712-table bound on shortest cuts**

若不对称方向的较小割侧仅有58点，奇表数至少1712。这里同时计入重伙伴、无见证点和跨层边。

If the smaller side of an asymmetric cut has just 58 points, at least 1712 tables are odd. The accounting combines heavy partners, unmarked points and crossing edges.

Lean 从分类预算和前两篇的限制排除不足88的余量。

Lean excludes excess below 88 using the class budgets and the preceding two bounds.

[中文稿](../839/ZH.md) · [English](../839/EN.md) · [中文 PDF](../839/ZH.pdf) · [English PDF](../839/EN.pdf) · [Lean](../839/P839.lean) · [Build](../839/build.log) · [Checks](../839/check.log) · [Pages](../839/visual.log) · [Replay](../839/proof.zip) · [SHA256](../839/SHA256SUMS)

### 840　不对称分支的分段界与零副本检验

**Piecewise asymmetric bounds and a zero-copy test**

方向不对称时奇表至少1668张。若副本为零，则奇权三元组至少556个。两个阈值可按较小割侧大小进一步区分。

With asymmetric directions at least 1668 tables are odd. If the copy count is zero at least 556 triples have odd weight. Both thresholds refine by smaller cut size.

Lean 合并割长、奇表与奇修正下界并以权重奇偶性取整。

Lean merges cut sizes and bounds on odd tables and corrections, then rounds by weight parity.

[中文稿](../840/ZH.md) · [English](../840/EN.md) · [中文 PDF](../840/ZH.pdf) · [English PDF](../840/EN.pdf) · [Lean](../840/P840.lean) · [Build](../840/build.log) · [Checks](../840/check.log) · [Pages](../840/visual.log) · [Replay](../840/proof.zip) · [SHA256](../840/SHA256SUMS)

## V　副本下界与零副本检验 · V   Copy bounds and zero-copy tests

### 841　三名伙伴的路径中心与额外位置

**Path centers and extra positions for three partners**

零方向下，若活动列重仅二或至少56，二重列恰用三名伙伴，则轻列数至多为活动点超出165的两倍再加二。

With zero directions and active weights two or at least 56, if light columns use exactly three partners, the light count is at most twice the excess support over 165 plus two.

Lean 合并邻域内外计数和额外位置条件。程序枚举三点上的所有森林。

Lean combines neighborhood counts and extra positions. The program enumerates all forests on three vertices.

[中文稿](../841/ZH.md) · [English](../841/EN.md) · [中文 PDF](../841/ZH.pdf) · [English PDF](../841/EN.pdf) · [Lean](../841/P841.lean) · [Build](../841/build.log) · [Checks](../841/check.log) · [Pages](../841/visual.log) · [Replay](../841/proof.zip) · [SHA256](../841/SHA256SUMS)

### 842　从165至259个活动点的统一收费

**Unified charges for supports from 165 through 259**

在方向为零时，支撑在165至259之间便有 P 加 m 至少142。分界220处列重禁区发生变化。

With zero directions, supports from 165 to 259 force P plus m at least 142. The weight gap changes just after 220.

Lean 由各森林及共享伙伴情形给出统一的整数下限。

Lean derives one integer floor for the forest and shared-partner cases.

[中文稿](../842/ZH.md) · [English](../842/EN.md) · [中文 PDF](../842/ZH.pdf) · [English PDF](../842/EN.pdf) · [Lean](../842/P842.lean) · [Build](../842/build.log) · [Checks](../842/check.log) · [Pages](../842/visual.log) · [Replay](../842/proof.zip) · [SHA256](../842/SHA256SUMS)

### 843　不能由伙伴集覆盖的重列

**Heavy columns missed by the partner set**

在260至318点的非空零方向支撑内，至少55点为重列。该论证不要求伙伴集诱导森林。

A nonempty zero-direction support from 260 through 318 contains at least 55 heavy points. No forest hypothesis is needed on the partners.

Lean 验证重量禁区、伙伴集规模与覆盖外重列的费用。

Lean verifies the weight gap, partner size and cost of a heavy column beyond the cover.

[中文稿](../843/ZH.md) · [English](../843/EN.md) · [中文 PDF](../843/ZH.pdf) · [English PDF](../843/EN.pdf) · [Lean](../843/P843.lean) · [Build](../843/build.log) · [Checks](../843/check.log) · [Pages](../843/visual.log) · [Replay](../843/proof.zip) · [SHA256](../843/SHA256SUMS)

### 844　五圈伙伴集强制全部轻列二重

**A cyclic partner set forces all light columns to have weight two**

在260至286点区间，若伙伴集含圈，支撑至少275。此处连圈上的轻点也必须二重。

For support sizes from 260 to 286 a cyclic partner set forces at least 275 active points. Even a light point on the cycle must have weight two.

Lean 核验点位与配对容量，程序逐个比较五圈内外的可能中心。

Lean checks position and pairing capacities. The program tests the possible centers on and off a pentagon.

[中文稿](../844/ZH.md) · [English](../844/EN.md) · [中文 PDF](../844/ZH.pdf) · [English PDF](../844/EN.pdf) · [Lean](../844/P844.lean) · [Build](../844/build.log) · [Checks](../844/check.log) · [Pages](../844/visual.log) · [Replay](../844/proof.zip) · [SHA256](../844/SHA256SUMS)

### 845　五圈外重列的回流费用

**Heavy incidences returning to a pentagon**

五圈例外仍迫使 P 加 m 至少143。决定性的额外费用来自圈外重列无法在彼此之间容纳的伙伴。

The pentagon case still forces P plus m at least 143. The extra charge comes from exterior heavy columns unable to fit all partners among themselves.

Lean 合并外部预留、圈上费用和重列内部度上限。

Lean combines exterior reservations, cycle costs and internal heavy capacity.

[中文稿](../845/ZH.md) · [English](../845/EN.md) · [中文 PDF](../845/ZH.pdf) · [English PDF](../845/EN.pdf) · [Lean](../845/P845.lean) · [Build](../845/build.log) · [Checks](../845/check.log) · [Pages](../845/visual.log) · [Replay](../845/proof.zip) · [SHA256](../845/SHA256SUMS)

### 846　大支撑的两次矩估计与截断

**Two moment estimates and truncation for large supports**

零方向且 P 加 m 至多141时，活动支撑至多360点。若达到319点，所有六重以下及六重轻点的伙伴并至多七点。

At zero directions and P plus m at most 141 there are at most 360 active points. From size 319 onward the partners of all light points of weight at most six occupy at most seven positions.

Lean 验证反馈上界与小支撑的伙伴容量。

Lean verifies the iterative bounds and the partner capacity at smaller sizes.

[中文稿](../846/ZH.md) · [English](../846/EN.md) · [中文 PDF](../846/ZH.pdf) · [English PDF](../846/EN.pdf) · [Lean](../846/P846.lean) · [Build](../846/build.log) · [Checks](../846/check.log) · [Pages](../846/visual.log) · [Replay](../846/proof.zip) · [SHA256](../846/SHA256SUMS)

### 847　六个远点对唯一根的恢复

**Recovering a unique root from six remote vertices**

若轻点的六个伙伴全部来自同一个彼得森副本，且恰为其全部远点，那么这六点决定根。七名候选伙伴最多容纳七个这样的根。

If the six partners of a light point are exactly the six remote vertices in one Petersen copy, they determine the root. Seven candidate partners allow at most seven such roots.

Lean 穷举六圈上的对面配对并验证补点编码容量。程序在彼得森图的十个根逐个重建。

Lean checks opposite pairing on the hexagon and the capacity of missing-point codes. The program reconstructs all ten roots in the Petersen graph.

[中文稿](../847/ZH.md) · [English](../847/EN.md) · [中文 PDF](../847/ZH.pdf) · [English PDF](../847/EN.pdf) · [Lean](../847/P847.lean) · [Build](../847/build.log) · [Checks](../847/check.log) · [Pages](../847/visual.log) · [Replay](../847/proof.zip) · [SHA256](../847/SHA256SUMS)

### 848　大支撑上的六重列补价

**Paying the shortfall on weight-six columns**

活动点至少319且方向为零时，P 加 m 至少142。六重列中三次关联的不足可由伙伴端支付，单次关联用六圈恢复限制。

For at least 319 active points with zero directions, P plus m reaches 142. Partner incidences cover a shortfall at three copies. Hexagon reconstruction limits one-copy exceptions.

Lean 核验低关联分类及伙伴端费用的合并。

Lean verifies the low-incidence classification and combination with partner costs.

[中文稿](../848/ZH.md) · [English](../848/EN.md) · [中文 PDF](../848/ZH.pdf) · [English PDF](../848/EN.pdf) · [Lean](../848/P848.lean) · [Build](../848/build.log) · [Checks](../848/check.log) · [Pages](../848/visual.log) · [Replay](../848/proof.zip) · [SHA256](../848/SHA256SUMS)

### 849　零方向下的142界与小修正区间

**The 142 bound at zero directions and small corrections**

若 H 非空且 D 为零，P 加 m 至少142。若非零修正表数至多五，无需对方向或奇表数附加条件便有 P 至少138。

If H is nonempty and D vanishes, P plus m reaches 142. With at most five nonzero corrections at least 138 copies are necessary regardless of the direction and odd support cases.

Lean 汇合五段支撑上限，随后在奇修正至多四和全偶两个分支分别取整。

Lean joins five support intervals and rounds separately for at most four odd corrections and for even tables.

[中文稿](../849/ZH.md) · [English](../849/EN.md) · [中文 PDF](../849/ZH.pdf) · [English PDF](../849/EN.pdf) · [Lean](../849/P849.lean) · [Build](../849/build.log) · [Checks](../849/check.log) · [Pages](../849/visual.log) · [Replay](../849/proof.zip) · [SHA256](../849/SHA256SUMS)

### 850　彼得森计数的1296界与奇权三元组临界分解

**The 1296 bound for Petersen counts and the critical odd-triple decomposition**

对假设的57度摩尔图，三十倍诱导彼得森副本数加非零修正表数至少1296。无修正时副本至少142个。零副本时，若有奇表，奇权三元组至少432个，取等强制奇表图有指定的三角形分解。

In a hypothetical Moore graph of degree 57, thirty times the induced Petersen count plus the number of nonzero corrections reaches 1296. With no corrections at least 142 copies occur. At zero copies and positive odd support, at least 432 triples have odd weight. Equality forces a prescribed triangle decomposition.

Lean 从两分支不等式证明三元组结论和取等数值。合订版的 Series.lean 另对任意有限表列证明计数转移，并列明图论输入。

Lean proves the triple bounds and equality values from the two branch inequalities. Series.lean in the collection also proves the transfer for finite table lists and specifies graph inputs.

[中文稿](../850/ZH.md) · [English](../850/EN.md) · [中文 PDF](../850/ZH.pdf) · [English PDF](../850/EN.pdf) · [Lean](../850/P850.lean) · [Build](../850/build.log) · [Checks](../850/check.log) · [Pages](../850/visual.log) · [Replay](../850/proof.zip) · [SHA256](../850/SHA256SUMS)
