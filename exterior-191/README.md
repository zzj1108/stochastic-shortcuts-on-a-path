[总目录 · Index](../README.md) · [上一篇 · Previous](../papers/190.md)

# 191　第三层上的两套完全图覆盖

**Two simultaneous complete graph covers on the last layer**

Zijia Zhang · 2026-12-19

[中文 PDF](ZH.pdf) · [English PDF](EN.pdf) · [Lean](Main.lean) · [Log](build-log.txt) · [ZIP](Lean.zip)

假设双重补全存在。固定外部线 l。令 F 为与 l 相交的其余 448 条线，D 为其诱导邻接。每条线用交点和与 l 张成的平面标记。八个点、八个面产生 64 格，每格为去掉 l 的线束，大小七。由第 185 篇，D 的度为七。

两个不同的 F 顶点若同行或同列，它们相交，故在外部图距离为三。反之，两条相交的线若在 l 上有不同交点，便与 l 共面。因此每个闭邻域在八行八列各取一次，任意两行之间及任意两列之间的边都是完美匹配。

沿任一行之间的匹配，其逆就是反向匹配。因此每个连通分量在所有行有相同大小 r，在所有列也有相同大小 r。这个结论不要求分量填满所经过的格。

## English

Assume two completions and fix an exterior line l. Let F comprise the other 448 lines meeting l, with induced adjacency D. Label each line by its intersection point and its span plane with l. Eight points and eight planes give 64 cells, each a pencil minus l of size seven. Paper 185 gives degree seven.

Two distinct vertices sharing a row or column meet, hence have exterior distance three. Conversely, intersecting lines meeting l at distinct points are coplanar with l. Each closed neighborhood thus uses every row and every column once. Edges between any two rows, and likewise any two columns, are perfect matchings.

Reversing the matching gives its inverse. Each component consequently has the same size r in every row and also in every column. This does not yet imply that occupied cells are full.

## 形式化范围 · Formal scope

Lean 由覆盖的唯一邻点性质证明互逆匹配及分量保持。两套覆盖的几何来源见正文。 | Lean derives inverse matchings and component preservation from unique lifts. The two geometric covers are justified in the text.

Lean 4.19.0 · Std · `lean Main.lean` · SHA-256 (Lean.zip) `5bdd7f87e935362758e725e0aa97cb020e2c0b8a38c7e51e1c086e0965098255`

Zijia Zhang 发起并指导研究。ChatGPT 协助推导、形式化与双语写作。工作稿未经同行评审。 Directed by Zijia Zhang with ChatGPT assistance in derivation, formalization and writing. Working note, not peer reviewed.
