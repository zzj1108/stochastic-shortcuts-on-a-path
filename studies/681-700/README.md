# 57度摩尔图中的彼得森计数 · Studies 681–700

Zijia Zhang · 2026-12-29 · ChatGPT 协助研究与写作 · AI-assisted working papers · 未经同行评审

[项目首页](../../README.md) · [第700篇](../../papers/700.md) · [中文合订本](Moore-681-700-ZH.pdf) · [English volume](Moore-681-700-EN.pdf) · [完整复现包](Moore-681-700-Verified.zip) · [SHA-256](SHA256SUMS)

## 本批结论

先读第700篇。假设存在参数 (3250,57,0,1) 的简单图。P 是按顶点集计的诱导彼得森副本数。对每条非边，e 计分离运输中的偶置换，T 计所有二循环，修正为 T 减 e。d 计非零修正，m 计奇修正。B 计 e 为奇的表，b 计 e 偏离1540的表。

| 条件 | 计数结论 | 主要依据 |
|---|---|---|
| 两个分支均适用 | 30P+d ≥ b ≥ 822 | 第700篇 |
| B = 0 | b ≥ 2058，5P+2d ≥ 2084 | 第681–690篇 |
| B > 0 | 30P+m ≥ B ≥ 822 | 第691–695篇 |
| B > 0 且方向矩阵为零 | P+m ≥ 116 | 第696–699篇 |
| d = 0 | P ≥ 116，全偶分支进一步有 P ≥ 417 | 第700篇 |

若 P 为零，则 m 至少822，或 m 为零且 d 至少2058。两种可能均未排除。尚未得到无条件的彼得森正下界，也没有判定原图存在性。

## Results and scope

Read Study 700 first. The host is hypothetical. Write P for the number of induced Petersen vertex sets and d for the number of tables where the total transposition count differs from the even transport count. The combined bound is 30P+d ≥ 822. Zero corrections throughout imply P ≥ 116. Neither unconditional positivity nor existence of the host follows.

## 形式化范围 · Formal scope

[Series.lean](Series.lean) · [联合编译记录](Series.log) · [逐篇记录及哈希](verification.json) · [全量重放日志](replay_all.log)

独立源码的定理声明共计 80 条，包括辅助引理。每篇列出形式化范围。联合证明保留了以下输入，它们仍需按正文和前篇审读。

- **Bridge.Binary** uses parity, cancellation data after deletions and the alternative direction-graph budget derived from a small cover. Lean rules out a surviving trajectory and checks all residual degree choices.
- **Bridge.EvenBudget** assumes the numerical inequalities obtained from signed adjacency, spectral rank, mixing, peeling and charging. Lean verifies the resulting bounds on departures and copies.
- **Bridge.Quiet** records support ranges, incidence costs and exterior-centre inequalities when directions vanish. Lean checks the case combination, including the pentagon case.
- **Bridge.Inputs** combines these interfaces with copy double counting. Individual table identities are fields of S700.Table. The linked theorems are conditional on these inputs. The proof files do not yet derive every hypothesis from a definition of a Moore graph.

These are research drafts. Compilation, independent numerical checks and PDF comparisons do not amount to peer review. The individual papers include short lemmas and computational studies as well as synthesis papers. No priority claim is made.

## 复现 · Reproduction

解压完整复现包，在该目录中执行以下命令。Lean 4.19.0 使用 Std。重建页面使用 Python 3.12、PyMuPDF 1.26.6 与 Pillow 13.0.0。

```sh
PAGES=1 sh replay_all.sh
python bind_volumes.py
```

The first command checks the manifest, recompiles Series.lean, extracts each proof.zip in a fresh directory, reruns its calculations and compares the delivered PDFs and page hashes. Omit PAGES=1 to skip rendering. The second command makes navigable collected volumes and rechecks every imported page. Each individual proof.zip also works on its own via sh replay.sh. The four page counts per item are Chinese body and total, then English body and total. Rendering depends on the stated environment.

## 前序依据 · Earlier studies

本次重放只覆盖第681至700篇。前序工作稿按下列固定版本查阅。 Earlier papers are referenced at this pinned revision.

[443](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/9316515c7adf08b1f4563752f0766a19b9e5a906/papers/443.md) · [621](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/9316515c7adf08b1f4563752f0766a19b9e5a906/papers/621.md) · [638](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/9316515c7adf08b1f4563752f0766a19b9e5a906/papers/638.md) · [639](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/9316515c7adf08b1f4563752f0766a19b9e5a906/papers/639.md) · [647](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/9316515c7adf08b1f4563752f0766a19b9e5a906/papers/647.md) · [648](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/9316515c7adf08b1f4563752f0766a19b9e5a906/papers/648.md) · [650](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/9316515c7adf08b1f4563752f0766a19b9e5a906/papers/650.md) · [651](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/9316515c7adf08b1f4563752f0766a19b9e5a906/papers/651.md) · [655](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/9316515c7adf08b1f4563752f0766a19b9e5a906/papers/655.md) · [656](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/9316515c7adf08b1f4563752f0766a19b9e5a906/papers/656.md) · [660](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/9316515c7adf08b1f4563752f0766a19b9e5a906/papers/660.md) · [661](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/9316515c7adf08b1f4563752f0766a19b9e5a906/papers/661.md) · [665](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/9316515c7adf08b1f4563752f0766a19b9e5a906/papers/665.md) · [666](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/9316515c7adf08b1f4563752f0766a19b9e5a906/papers/666.md) · [667](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/9316515c7adf08b1f4563752f0766a19b9e5a906/papers/667.md) · [668](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/9316515c7adf08b1f4563752f0766a19b9e5a906/papers/668.md) · [669](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/9316515c7adf08b1f4563752f0766a19b9e5a906/papers/669.md) · [671](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/9316515c7adf08b1f4563752f0766a19b9e5a906/papers/671.md) · [672](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/9316515c7adf08b1f4563752f0766a19b9e5a906/papers/672.md) · [675](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/9316515c7adf08b1f4563752f0766a19b9e5a906/papers/675.md) · [678](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/9316515c7adf08b1f4563752f0766a19b9e5a906/papers/678.md) · [679](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/9316515c7adf08b1f4563752f0766a19b9e5a906/papers/679.md) · [680](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/9316515c7adf08b1f4563752f0766a19b9e5a906/papers/680.md)

## 分篇目录 · Individual papers

### 681　全偶运输迫使每条边的比值被四整除

**Even transport counts force divisibility by four on every edge**

全偶时每条原图边上的四次余项比值被四整除，偏差表数不限。

Even tables force divisibility of every edge ratio by four with no sparsity assumption.

Lean 核验传递中的模四运算及奇度求和。

Lean checks modular transfer and odd-degree summation.

[中文稿](../681/ZH.md) · [English](../681/EN.md) · [中文 PDF](../681/ZH.pdf) · [English PDF](../681/EN.pdf) · [Lean](../681/P681.lean) · [Build](../681/build.log) · [Checks](../681/check.log) · [Pages](../681/visual.log) · [Replay](../681/proof.zip) · [SHA256](../681/SHA256SUMS)

### 682　余项除四后的二元交换空间

**The binary commutant after dividing the residual by four**

全偶时 e 同余二模四的表组成偶度图，并决定边标签至多相差一次整体翻转。

In the even branch the tables at residue two modulo four form an even-degree graph determining edge labels up to complementation.

Lean 核验成对抵消、行和及提升。

Lean checks cancellation, row sums and lifting.

[中文稿](../682/ZH.md) · [English](../682/EN.md) · [中文 PDF](../682/ZH.pdf) · [English PDF](../682/EN.pdf) · [Lean](../682/P682.lean) · [Build](../682/build.log) · [Checks](../682/check.log) · [Pages](../682/visual.log) · [Replay](../682/proof.zip) · [SHA256](../682/SHA256SUMS)

### 683　四次余项的顶点覆盖与不交位置下界

**Vertex covers and disjoint entries of a quartic residual**

全偶分支的归一化余项至少需614点覆盖，并有409个不交位置。

The normalized residual in the even branch needs 614 covering vertices and has 409 disjoint entries.

Lean 证明四种谱预算下的秩、覆盖和圈列计费。

Lean checks rank, cover and cycle costs under four spectral budgets.

[中文稿](../683/ZH.md) · [English](../683/EN.md) · [中文 PDF](../683/ZH.pdf) · [English PDF](../683/EN.pdf) · [Lean](../683/P683.lean) · [Build](../683/build.log) · [Checks](../683/check.log) · [Pages](../683/visual.log) · [Replay](../683/proof.zip) · [SHA256](../683/SHA256SUMS)

### 684　任意中点的参考路与异常伙伴的局部价格

**Reference paths at arbitrary centers and the local cost of a partner**

若 r(v) 至多 k，则每个异常伙伴 u 满足 q(u)+r(v)+a(v) 至少57。

For r(v) at most k each exceptional partner u satisfies q(u)+r(v)+a(v) at least 57.

Lean 核验单射、参照与消去计费。

Lean checks injections, references and cancellation accounting.

[中文稿](../684/ZH.md) · [English](../684/EN.md) · [中文 PDF](../684/ZH.pdf) · [English PDF](../684/EN.pdf) · [Lean](../684/P684.lean) · [Build](../684/build.log) · [Checks](../684/check.log) · [Pages](../684/visual.log) · [Replay](../684/proof.zip) · [SHA256](../684/SHA256SUMS)

### 685　用同一顶点集覆盖异常非边并统一边比值

**One vertex set covers deviations and unifies edge ratios**

全偶时，异常度超过 k 或两种邻接数之和至少57减 k 的点至少600个。

In the even branch at least 600 vertices cross the exceptional or combined neighborhood threshold.

Lean 核验双向计费、混合式与覆盖下界。

Lean checks bilateral costs, mixing and cover bounds.

[中文稿](../685/ZH.md) · [English](../685/EN.md) · [中文 PDF](../685/ZH.pdf) · [English PDF](../685/EN.pdf) · [Lean](../685/P685.lean) · [Build](../685/build.log) · [Checks](../685/check.log) · [Pages](../685/visual.log) · [Replay](../685/proof.zip) · [SHA256](../685/SHA256SUMS)

### 686　守恒式的余量控制异常度尾部

**Conservation slack controls the exceptional degree tail**

全偶分支中异常度超过四的总量至多为六倍边点差。

In the even branch total excess above degree four is at most six times the edge-vertex gap.

Lean 核验截断、逐点余量和总计费。

Lean checks truncation, endpoint slack and aggregate cost.

[中文稿](../686/ZH.md) · [English](../686/EN.md) · [中文 PDF](../686/ZH.pdf) · [English PDF](../686/EN.pdf) · [Lean](../686/P686.lean) · [Build](../686/build.log) · [Checks](../686/check.log) · [Pages](../686/visual.log) · [Replay](../686/proof.zip) · [SHA256](../686/SHA256SUMS)

### 687　对重叠邻域计数的两次谱估计

**Two spectral estimates for overlapping neighborhood counts**

重叠邻域的两次谱尾界可用整数有理式计算，显式保留交集代价。

A two-stage spectral tail bound for overlapping neighborhoods retains an explicit intersection cost.

Lean 核验尾界取整与放宽。

Lean checks tail rounding and relaxation.

[中文稿](../687/ZH.md) · [English](../687/EN.md) · [中文 PDF](../687/ZH.pdf) · [English PDF](../687/EN.pdf) · [Lean](../687/P687.lean) · [Build](../687/build.log) · [Checks](../687/check.log) · [Pages](../687/visual.log) · [Replay](../687/proof.zip) · [SHA256](../687/SHA256SUMS)

### 688　全偶分支的2058张偏差表下界

**At least 2058 deviating tables in the even branch**

全偶时偏离1540的表至少2058张，30P+2d至少4116加奇修正数。

The even branch forces at least 2058 deviations and 30P+2d at least 4116 plus the odd correction count.

Lean 验证全部端点数及显式输入下的最终推论。

Lean checks every endpoint count and the final implication from explicit inputs.

[中文稿](../688/ZH.md) · [English](../688/EN.md) · [中文 PDF](../688/ZH.pdf) · [English PDF](../688/EN.pdf) · [Lean](../688/P688.lean) · [Build](../688/build.log) · [Checks](../688/check.log) · [Pages](../688/visual.log) · [Replay](../688/proof.zip) · [SHA256](../688/SHA256SUMS)

### 689　用修正度的尾部替代逐边收费

**Replacing per-edge charges by correction degree tails**

全偶时四倍偏差端点数及22度以上点数之和至多10P+4d。

In the even branch four times the endpoint count plus four times the count at degree at least 22 is at most 10P+4d.

Lean 核验局部与总成本。

Lean verifies local and aggregate charges.

[中文稿](../689/ZH.md) · [English](../689/EN.md) · [中文 PDF](../689/ZH.pdf) · [English PDF](../689/EN.pdf) · [Lean](../689/P689.lean) · [Build](../689/build.log) · [Checks](../689/check.log) · [Pages](../689/visual.log) · [Replay](../689/proof.zip) · [SHA256](../689/SHA256SUMS)

### 690　嵌套集合的移谱剥离与全偶分支的417界

**Shifted mixing for nested deletions and the even-branch bound of 417**

全偶时5P+2d至少2084，若修正全零则至少417个副本。

In the even branch 5P+2d is at least 2084, giving at least 417 copies if there are no corrections.

Lean 核验移谱剥离的数值矛盾及副本消元。

Lean checks the numerical peeling contradiction and copy elimination.

[中文稿](../690/ZH.md) · [English](../690/EN.md) · [中文 PDF](../690/ZH.pdf) · [English PDF](../690/EN.pdf) · [Lean](../690/P690.lean) · [Build](../690/build.log) · [Checks](../690/check.log) · [Pages](../690/visual.log) · [Replay](../690/proof.zip) · [SHA256](../690/SHA256SUMS)

### 691　删除后矩形消去式中的零行成本

**The cost of vanishing rows after rectangular restriction**

删点后的矩形消去式给出按零行数分解的度数下界。

A cancellation-sensitive degree budget holds after vertex deletion.

Lean 核验逐行归纳及轻根消元。

Lean checks the row induction and light-root elimination.

[中文稿](../691/ZH.md) · [English](../691/EN.md) · [中文 PDF](../691/ZH.pdf) · [English PDF](../691/EN.pdf) · [Lean](../691/P691.lean) · [Build](../691/build.log) · [Checks](../691/check.log) · [Pages](../691/visual.log) · [Replay](../691/proof.zip) · [SHA256](../691/SHA256SUMS)

### 692　一个与支撑长度无关的最大度定理

**A maximum-degree theorem independent of support length**

严格稀疏时最大度超过半距，并有统一的线性下界。

Strict sparsity forces maximum degree above half distance with a uniform linear bound.

Lean 从相消预算核验两个结论。

Lean derives both bounds from the cancellation budget.

[中文稿](../692/ZH.md) · [English](../692/EN.md) · [中文 PDF](../692/ZH.pdf) · [English PDF](../692/EN.pdf) · [Lean](../692/P692.lean) · [Build](../692/build.log) · [Checks](../692/check.log) · [Pages](../692/visual.log) · [Replay](../692/proof.zip) · [SHA256](../692/SHA256SUMS)

### 693　终点最大度反馈与二十八点覆盖

**Feedback from terminal degree and a 28-vertex cover**

至多820张奇表可由二十八点覆盖。

At most 820 odd tables admit a cover of size at most 28.

Lean 核验费用传递、任意轨迹及终点矛盾。

Lean checks conditional charges, arbitrary trajectories and terminal exclusion.

[中文稿](../693/ZH.md) · [English](../693/EN.md) · [中文 PDF](../693/ZH.pdf) · [English PDF](../693/EN.pdf) · [Lean](../693/P693.lean) · [Build](../693/build.log) · [Checks](../693/check.log) · [Pages](../693/visual.log) · [Replay](../693/proof.zip) · [SHA256](../693/SHA256SUMS)

### 694　方向图的二层邻域与互不相交的外部行

**Two layers in the direction graph and disjoint exterior rows**

方向图二层树可与外部行费用相加，二十七点覆盖下门槛为870。

Two-layer and exterior costs add, giving 870 under a 27-point cover.

Lean 核验一般分组下界和有限最小值。

Lean checks grouped bounds and a finite minimum.

[中文稿](../694/ZH.md) · [English](../694/EN.md) · [中文 PDF](../694/ZH.pdf) · [English PDF](../694/EN.pdf) · [Lean](../694/P694.lean) · [Build](../694/build.log) · [Checks](../694/check.log) · [Pages](../694/visual.log) · [Replay](../694/proof.zip) · [SHA256](../694/SHA256SUMS)

### 695　按行组恢复偶性与822张奇表下界

**Recovering parity by row groups and the 822 odd-table bound**

非零奇表数至少822。

A positive odd-table count is at least 822.

Lean 核验偶权取整、有限极值及门槛合成。

Lean checks even-weight rounding, finite minimization and the threshold implication.

[中文稿](../695/ZH.md) · [English](../695/EN.md) · [中文 PDF](../695/ZH.pdf) · [English PDF](../695/EN.pdf) · [Lean](../695/P695.lean) · [Build](../695/build.log) · [Checks](../695/check.log) · [Pages](../695/visual.log) · [Replay](../695/proof.zip) · [SHA256](../695/SHA256SUMS)

### 696　保留原列的奇邻域并集下界

**An odd-neighbourhood bound retaining the original column**

零方向时每个活动列满足 u 至少为一加 k 乘59减 k 的积。

With zero directions every active column satisfies u at least 1+k(59-k).

Lean 核验路数消元和重量禁区。

Lean checks path-count elimination and forbidden weights.

[中文稿](../696/ZH.md) · [English](../696/EN.md) · [中文 PDF](../696/ZH.pdf) · [English PDF](../696/EN.pdf) · [Lean](../696/P696.lean) · [Build](../696/build.log) · [Checks](../696/check.log) · [Pages](../696/visual.log) · [Replay](../696/proof.zip) · [SHA256](../696/SHA256SUMS)

### 697　外部中心占用与高列重分支的副本下界

**Exterior centres and a copy bound for heavy columns**

零方向且活动列重至少58时，P 加 m 至少116。

With zero directions and active weights at least 58, P plus m is at least 116.

Lean 核验二阶计数及重列、单轻列的最后消元。

Lean checks second-moment arithmetic and the heavy and single-light eliminations.

[中文稿](../697/ZH.md) · [English](../697/EN.md) · [中文 PDF](../697/ZH.pdf) · [English PDF](../697/EN.pdf) · [Lean](../697/P697.lean) · [Build](../697/build.log) · [Checks](../697/check.log) · [Pages](../697/visual.log) · [Replay](../697/proof.zip) · [SHA256](../697/SHA256SUMS)

### 698　彼得森副本内的精确分摊上限

**An exact sharing bound inside a Petersen copy**

逐副本分摊上限从36降到30。

The per-copy sharing bound falls from 36 to 30.

Lean 从四种内部度限制推出上限，复算穷举1024个点集。

Lean derives the cap from four degree conditions. The replay checks 1024 subsets.

[中文稿](../698/ZH.md) · [English](../698/EN.md) · [中文 PDF](../698/ZH.pdf) · [English PDF](../698/EN.pdf) · [Lean](../698/P698.lean) · [Build](../698/build.log) · [Checks](../698/check.log) · [Pages](../698/visual.log) · [Replay](../698/proof.zip) · [SHA256](../698/SHA256SUMS)

### 699　零方向奇表图的116界与五圈例外

**A 116 bound for zero directions and the exceptional pentagon**

奇表非空且方向全零时，P 加奇修正数至少116。

With nonempty odd tables and zero directions, P plus the odd correction count is at least 116.

Lean 核验分段预算、森林和五圈的代价及区间合并。

Lean checks interval budgets, forest and pentagon costs and interval assembly.

[中文稿](../699/ZH.md) · [English](../699/EN.md) · [中文 PDF](../699/ZH.pdf) · [English PDF](../699/EN.pdf) · [Lean](../699/P699.lean) · [Build](../699/build.log) · [Checks](../699/check.log) · [Pages](../699/visual.log) · [Replay](../699/proof.zip) · [SHA256](../699/SHA256SUMS)

### 700　彼得森计数的822界、交换平衡与零副本障碍

**An 822 bound, exchange balance and the obstruction to zero Petersen copies**

全局有30P+d至少822。逐表修正全零时 P 至少116。

Globally 30P+d is at least 822. With every correction zero P is at least 116.

Lean 核验逐表恒等式的汇总、条件合并与等号数值限制。

Lean checks aggregation, conditional synthesis and numerical equality restrictions.

[中文稿](../700/ZH.md) · [English](../700/EN.md) · [中文 PDF](../700/ZH.pdf) · [English PDF](../700/EN.pdf) · [Lean](../700/P700.lean) · [Build](../700/build.log) · [Checks](../700/check.log) · [Pages](../700/visual.log) · [Replay](../700/proof.zip) · [SHA256](../700/SHA256SUMS)
