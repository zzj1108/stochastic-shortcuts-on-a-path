[总目录 · Index](../README.md) · [上一篇 · Previous](../papers/195.md)

# 196　112 点分量的交替匹配与邻域选择

**Alternating matchings in a component of size 112**

Zijia Zhang · 2026-12-19

[中文 PDF](ZH.pdf) · [English PDF](EN.pdf) · [Lean](Main.lean) · [Log](build-log.txt) · [ZIP](Lean.zip)

取第 194 篇中 t=2 的分量 S。以八行、八列为两侧，其占格构成简单二正则二部图，故为偶圈的不交并。记圈长为 2k，k 至少为二，各 k 之和为八。偶圈的两套交替完美匹配称为两个方向，每个方向包括 k 格、7k 个顶点。

任意顶点的闭邻域是占格图的完美匹配。沿圈选中一边，就必须跳过下一边，再选中随后一边。因此闭邻域在每个圈都恰选一个方向，且在自身所在圈必选自身方向。相反方向的两个顶点在分量内既不相邻也无公共邻点。

固定一个方向。它的 7k 个顶点各出现于八个闭邻域，一个选择该方向的闭邻域贡献 k 次。故 112 个根中恰有 56 个选择这个方向。若只有一个圈，两个方向就分离了分量，矛盾。

## English

Consider a component S with t=2 in Paper 194. Its occupied cells form a simple two-regular bipartite graph on eight rows and eight columns. It splits into cycles of length 2k with k at least two and the k values summing to eight. Call the two alternating perfect matchings of a cycle its orientations. Each has k cells and 7k vertices.

Every closed neighborhood selects a perfect matching of the support. Selecting an edge forces skipping the next and selecting the following edge. Thus each cycle supplies one orientation, necessarily the root's own in its home cycle. Opposite orientations of one cycle admit neither an edge nor a common neighbor within S.

Fix an orientation. Its 7k vertices each occur in eight closed neighborhoods and a selecting root contributes k occurrences. Exactly 56 of the 112 roots select it. A single cycle would separate the two orientations, contradicting connectivity.

## 形式化范围 · Formal scope

Lean 核验交替传播、共同选择的互斥性及选择数。二正则分解与双计数的建立见正文。 | Lean checks alternating propagation, exclusion and the selector count. Cycle decomposition and the double count are written.

Lean 4.19.0 · Std · `lean Main.lean` · SHA-256 (Lean.zip) `09cffc28ed00d45dfefee9cefb6767c5bb7328b2311fb734afbb1db3485c86d2`

Zijia Zhang 发起并指导研究。ChatGPT 协助推导、形式化与双语写作。工作稿未经同行评审。 Directed by Zijia Zhang with ChatGPT assistance in derivation, formalization and writing. Working note, not peer reviewed.
