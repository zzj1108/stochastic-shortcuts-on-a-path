[返回总目录 · Home](../../README.md)　·　[581–600](../README.md)　·　[整合卷 XIII · Model](../../integrated/13/README.md)

# 五圈着色与彼得森计数 / Pentagon colourings and Petersen counts

Zijia Zhang · 2026 · Working papers with AI assistance · 未经同行评审

这里收录已完成独立复算的长篇工作稿。601–609 讨论固定五圈的着色。自 610 起研究彼得森计数，复现依赖见各篇说明。是否存在满足这些假设的 57 度摩尔图，仍未由这些结果判定。每份复现包内附新旧模块清单、Lean 4.19.0 源码、检查日志与补充计算。在解压目录运行 `sh replay.sh` 和 `python check.py`。形式化的具体范围见各篇。

Only completed studies are listed. Studies from 610 onward study Petersen counts. See individual dependencies. All graph implications are conditional on the host. No existence claim is made. Each archive includes the dependencies and a manifest of new modules. Rebuild with Lean 4.19.0 using `sh replay.sh`, then verify supplementary computations with `python check.py`.

## [601　固定五圈的着色唯一性与二十点缺口](../../papers/601.md)

**Rigidity at a fixed pentagon and a gap of twenty**

固定同一个五圈，若两种合格着色分别有 M≥536 和 M′≥531 个单色远点，则二者均恰有 550 个，且存在唯一的颜色置换同时匹配边缘色类及单色块。无需限制两个单色点集的交集。

For two such colourings at the same pentagon, M≥536 and M′≥531 force both counts to equal 550. A unique permutation matches both rim classes and monochromatic blocks. There is no assumption on the intersection of the two unions.

[中文 PDF](../601/ZH.pdf) · [English PDF](../601/EN.pdf) · [Lean](../601/P601.lean) · [Log](../601/build.log) · [复现包 · Reproduce](../601/proof.zip)

## [602　从两两关联到一百点缺口](../../papers/602.md)

**Pair correlations and a gap of one hundred**

若第一份着色至少有 536 个单色远点，第二份至少有 451 个，则两者都达到 550，并且仅差唯一的颜色重命名。第二份恰有 450 个时，两份单色集合的交集只能有 50 或 450 个点。

If the first count is at least 536 and the second at least 451, both counts equal 550 and a unique relabelling matches the two colourings. At a second count of 450 the two monochromatic sets intersect in exactly 50 or 450 vertices.

[中文 PDF](../602/ZH.pdf) · [English PDF](../602/EN.pdf) · [Lean](../602/P602.lean) · [Log](../602/build.log) · [复现包 · Reproduce](../602/proof.zip)

## [603　边缘分支与单色远点的空区间](../../papers/603.md)

**Rim components and a forbidden interval**

已知一种合格着色的单色数至少为 536，则同五圈上另一种合格着色的单色数只能为 550、450 或至多 415。计数为 450 时，新单色集合完全包含于旧集合，且至少两个不同的旧色各含一个五点边缘分支。

Given one admissible colouring with count at least 536, another at the same pentagon has count 550, 450 or at most 415. At 450 the new monochromatic set lies inside the old one and two distinct old colours each contain a five-vertex rim component.

[中文 PDF](../603/ZH.pdf) · [English PDF](../603/EN.pdf) · [Lean](../603/P603.lean) · [Log](../603/build.log) · [复现包 · Reproduce](../603/proof.zip)

## [604　两份未饱和着色的联合损失](../../papers/604.md)

**Joint deficits without a saturated reference**

若 M 加 M′ 至少为 1061，则两份着色有唯一的颜色匹配置换，单色远点集合相同，两份计数也相等。无需预先知道其中任何一份达到饱和值。

If M plus M′ is at least 1061, a unique permutation matches the two colourings. Their monochromatic sets coincide and their counts agree. Neither colouring needs to be known to attain saturation.

[中文 PDF](../604/ZH.pdf) · [English PDF](../604/EN.pdf) · [Lean](../604/P604.lean) · [Log](../604/build.log) · [复现包 · Reproduce](../604/proof.zip)

## [605　双向计费与五圈着色的分离界](../../papers/605.md)

**Separation by two directed counts**

若两份着色不能由颜色置换互相得到，则 4M+3M′ 和 3M+4M′ 同时不超过 3650。因此总计数至多为 1042。总计数达到 1043 即可唯一匹配两份着色，且两份单色远点集相同。

If the two colourings are inequivalent, both 4M+3M′ and 3M+4M′ are at most 3650. In particular their sum of counts is at most 1042. A total of at least 1043 forces a unique matching and identical monochromatic sets.

[中文 PDF](../605/ZH.pdf) · [English PDF](../605/EN.pdf) · [Lean](../605/P605.lean) · [Log](../605/build.log) · [复现包 · Reproduce](../605/proof.zip)

## [606　交格中的双向重复对](../../papers/606.md)

**Shared repetitions in colour intersections**

不等价着色的单色远点数之和至多为 1026。因此两份计数各达到 514 即有唯一的颜色置换同时匹配边缘类与单色块。

Inequivalent colourings have total monochromatic count at most 1026. If each count reaches 514, a unique permutation matches both the rim classes and their monochromatic blocks.

[中文 PDF](../606/ZH.pdf) · [English PDF](../606/EN.pdf) · [Lean](../606/P606.lean) · [Log](../606/build.log) · [复现包 · Reproduce](../606/proof.zip)

## [607　两种着色的四格交换与共同颜色类](../../papers/607.md)

**Four-cell exchanges and shared colour classes**

只要共有一个完整颜色类且 M+M′≥1021，两份着色就由唯一的颜色置换相互确定。恰有两行分裂时，按交换宽度从一到五，两侧总损失至少为 80、136、168、176、190。

One shared class and M+M′≥1021 force a unique relabelling. With precisely two split rows, the total losses for exchange widths one through five are at least 80, 136, 168, 176 and 190, respectively.

[中文 PDF](../607/ZH.pdf) · [English PDF](../607/EN.pdf) · [Lean](../607/P607.lean) · [Log](../607/build.log) · [复现包 · Reproduce](../607/proof.zip)

## [608　五行分裂的损失与逐行估计的极限](../../papers/608.md)

**Loss under full splitting and limits of row estimates**

在同一五圈上，总数达到 1021 时两份着色只差唯一的颜色置换，无需先给出完整共同色类。五行全分裂时总数至多为 1016。以上两项由 Lean 从图与着色假设推出。

At a common pentagon a total of at least 1021 forces a unique relabelling without assuming any shared class. With all five rows split, the total is at most 1016. Both statements follow in Lean from the graph and colouring assumptions.

[中文 PDF](../608/ZH.pdf) · [English PDF](../608/EN.pdf) · [Lean](../608/P608.lean) · [Log](../608/build.log) · [复现包 · Reproduce](../608/proof.zip)

## [609　二十五个交格的二次不等式与着色分离](../../papers/609.md)

**Quadratic inequalities on twenty-five cells and separation of colourings**

同一五圈上总数至少为 1001 时，颜色置换唯一，总数恰为 1001 被排除。五行全分裂时总数至多为 998。Lean 从图与着色假设推出两行交换的 1000 上界，并在取等时排除对称差 98。附录 D4 另从图的模五限制排除 6 组计数解。完整结论还使用第 09–12、19–39 节的书面证明与独立枚举证书，未全部在 Lean 内核中验证。

At a common pentagon a total of at least 1001 forces a unique relabelling, which rules out the odd total 1001 itself. Full splitting gives a total at most 998. Lean proves the two-row bound of 1000 from the graph and colouring assumptions and excludes symmetric difference 98 at equality. Appendix D4 excludes six census cases at graph level. The overall result also uses written arguments and separate enumeration certificates in Sections 09–12 and 19–39.

[中文 PDF](../609/ZH.pdf) · [English PDF](../609/EN.pdf) · [Lean](../609/P609.lean) · [Log](../609/build.log) · [复现包 · Reproduce](../609/proof.zip)

## [610　十三点诱导子图计数与彼得森副本的整数下界](../../papers/610.md)

**Thirteen-vertex censuses and integral bounds on Petersen copies**

将至多十三点的 75,332 种图型的单点扩张方程精确化为七个参数和十三条不可删的不等式。若十二点型 A 达到 95,855,760,000 则 P 模三余一。未指定辅助参数时这组方程仍允许 P=0。

The one-vertex extension equations on 75,332 types reduce to seven parameters and thirteen irredundant inequalities. Saturating type A forces P congruent to one modulo three. With the auxiliaries free, zero survives.

[中文 PDF](../610/ZH.pdf) · [English PDF](../610/EN.pdf) · [Lean](../610/P610.lean) · [Log](../610/build.log) · [复现包 · Reproduce](../610/proof.zip)

## [611　十四点扩张的整数投影与彼得森副本的四条下界](../../papers/611.md)

**Integral projection at order fourteen and four lower bounds on Petersen copies**

确定十四点单点扩张表在 P、A、B、E 上的整数投影。A 达到 95,855,760,000 时，P 模六余四。P 为零时 A 至多为 95,855,759,998，达到此值时 B 仅剩四个候选。单靠这些条件尚不能排除零。

We project the order-fourteen census onto P, A, B and E. At A=95,855,760,000 the Petersen count is four modulo six. At P=0 the maximum A in this relaxation is two smaller and permits only four B values at equality.

[中文 PDF](../611/ZH.pdf) · [English PDF](../611/EN.pdf) · [Lean](../611/P611.lean) · [Log](../611/build.log) · [复现包 · Reproduce](../611/proof.zip)

## [612　两种十二点图的共同补全与彼得森缺额的传递](../../papers/612.md)

**Shared completions of two cubic patterns and transfer of the Petersen deficit**

把两类十二点图上的活动位置通过共同的十四点副本逐一对应，证明 100(T−P) ≤ 27(360T−A)，其中 T=266266000。零副本强制 A ≤ 94869589629。尚未确定 A 的全局下界。

A marked correspondence through fourteen-vertex copies gives 100(T−P) ≤ 27(360T−A) with T=266266000. Zero Petersen copies would force A ≤ 94869589629. No global lower bound for A is assumed or proved.

[中文 PDF](../612/ZH.pdf) · [English PDF](../612/EN.pdf) · [Lean](../612/P612.lean) · [Log](../612/build.log) · [复现包 · Reproduce](../612/proof.zip)

## [613　四种诱导图的重数与十八点计数的双向约束](../../papers/613.md)

**Four induced multiplicities and a two-sided test at order eighteen**

由十五至十八点的四种诱导图得到 3W−5U ≤ 6Y 与 18Y ≤ 3U−W。若 P=0 且 A=94869589629，则 Y 只能取 591702221 或 591702222。两种可能尚未排除。

Four induced counts give 3W−5U ≤ 6Y and 18Y ≤ 3U−W. For P=0 and A=94869589629 the only remaining Y values are 591702221 and 591702222. Neither is excluded.

[中文 PDF](../613/ZH.pdf) · [English PDF](../613/EN.pdf) · [Lean](../613/P613.lean) · [Log](../613/build.log) · [复现包 · Reproduce](../613/proof.zip)

## [614　三角闭路的循环分拆与彼得森下界](../../papers/614.md)

**Cycle partitions of triangular walks and a Petersen lower bound**

把闭合十三点图识别为三循环，给出任意数量独立置换的整数投影。P=0 强制 A≤94799148888，排除第 613 篇的两个联合端点。若 A≥94869589629，则 P≥6339667。

Identifying the closed pattern with a three-cycle gives an exact projection for independent permutations. At zero, A≤94799148888 excludes both former joint endpoints. For A≥94869589629 at least 6339667 Petersen copies are necessary.

[中文 PDF](../614/ZH.pdf) · [English PDF](../614/EN.pdf) · [Lean](../614/P614.lean) · [Log](../614/build.log) · [复现包 · Reproduce](../614/proof.zip)

## [615　去掉两个符号的置换与十六点重叠定理](../../papers/615.md)

**Permutations with two deleted symbols and an overlap theorem on sixteen vertices**

将未闭合 A 与 54 元置换联系起来。若 H 数两份指定缺边图形成的十六点重叠，则 270P ≥ 33378345000−U−4H。在 P=0、A=94799148888 时 H 至少为 5967211248，并给出取等所需的三种循环型。

A family on 54 symbols encodes open A copies. Counting the specified sixteen-vertex overlaps H gives 270P ≥ 33378345000−U−4H. At zero with A=94799148888, H must reach at least 5967211248. Equality permits only three cycle types.

[中文 PDF](../615/ZH.pdf) · [English PDF](../615/EN.pdf) · [Lean](../615/P615.lean) · [Log](../615/build.log) · [复现包 · Reproduce](../615/proof.zip)

## [616　三角补全的逐边错位与二阶计数](../../papers/616.md)

**Local mismatches and second moments in triangle completion**

每条有向边的补全失败次数 m 不能为一。若同弧失败对总数 R≤4754750003，则 P≥1。给出 2R=U 的逐弧分类，尚无足以满足该条件的 R 上界。

The number m of failed completions at one directed arc cannot equal one. At most 4754750003 same-arc pairs of failures force P≥1. Equality in 2R≥U is classified. A sufficient upper bound on R remains open.

[中文 PDF](../616/ZH.pdf) · [English PDF](../616/EN.pdf) · [Lean](../616/P616.lean) · [Log](../616/build.log) · [复现包 · Reproduce](../616/proof.zip)

## [617　五循环的转角与两种重叠的联合障碍](../../papers/617.md)

**Five-cycle turns and a joint obstruction for two overlap counts**

在分支五循环与格点四循环的共同位置追踪转角，得到 R+2H+150P≥16831815000。P 为零时，第 615、616 篇的两个下端点不能同时取等。

Tracking common turns of branch five-cycles and cell quadrangles yields R+2H+150P≥16831815000, excluding simultaneous attainment of the two previous lower endpoints at zero.

[中文 PDF](../617/ZH.pdf) · [English PDF](../617/EN.pdf) · [Lean](../617/P617.lean) · [Log](../617/build.log) · [复现包 · Reproduce](../617/proof.zip)

## [618　长循环上的标记排斥与精确局部容量](../../papers/618.md)

**Exclusion of adjacent marks and exact local capacity on long cycles**

证明同一长循环的相邻位置不能同时接收标记，并构造所有局部独立位置集。得到 2R+4H+345P≥34091557500。逐表奇偶性进一步排除 P=0 时的取等。

Adjacent positions cannot both receive marks. Every independent position set has a local arc-disjoint construction. We obtain 2R+4H+345P≥34091557500 and exclude equality at zero by array parity.

[中文 PDF](../618/ZH.pdf) · [English PDF](../618/EN.pdf) · [Lean](../618/P618.lean) · [Log](../618/build.log) · [复现包 · Reproduce](../618/proof.zip)

## [619　逐表奇偶损失与四、六符号上的强制分解](../../papers/619.md)

**Array parity and forced decompositions on four and six symbols**

逐表计算奇偶余量得到 R+2H+180P≥17047075500。若每弧重数至多二且所有中心循环长至多五，长循环分解成四符号或六符号分量。再加 P=0、C=1616615000 时 R+2H≥17137848000。

Array parity yields R+2H+180P≥17047075500. With multiplicities at most two and centre cycles of length at most five, four- and six-symbol components are forced. With P zero and C=1616615000 this gives R+2H≥17137848000.

[中文 PDF](../619/ZH.pdf) · [English PDF](../619/EN.pdf) · [Lean](../619/P619.lean) · [Log](../619/build.log) · [复现包 · Reproduce](../619/proof.zip)

## [620　五循环邻域的奇配对与彼得森联合下界](../../papers/620.md)

**Odd pairing around five-cycles and a joint Petersen bound**

无需附加循环长度限制，证明 R+2H+180P≥17117100000+D₀/8。若 R+2H≤17117099999 则 P≥1。另给出总量模型中 P=0 的 Lean 证人。尚未获得无条件正下界。

Without a cycle-length restriction, R+2H+180P≥17117100000+D₀/8. If R+2H≤17117099999 then P≥1. A Lean witness permits zero in the aggregate model. Unconditional positivity remains open.

[中文 PDF](../620/ZH.pdf) · [English PDF](../620/EN.pdf) · [Lean](../620/P620.lean) · [Log](../620/build.log) · [复现包 · Reproduce](../620/proof.zip)
