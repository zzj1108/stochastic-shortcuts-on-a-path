[总目录 · Index](../README.md) · [上一篇 · Previous](../papers/196.md)

# 197　跨圈匹配的七点容量界

**A seven-point capacity bound between cycles**

Zijia Zhang · 2026-12-19

[中文 PDF](ZH.pdf) · [English PDF](EN.pdf) · [Lean](Main.lean) · [Log](build-log.txt) · [ZIP](Lean.zip)

在第 196 篇的分量中，取半长为 a 和 b 的不同圈，各固定一个方向 U 和 V。任取 U 的一格和 V 的一格。行间匹配把前格中选择 V 的点双射到后格中选择 U 的点，因为过任一端点的闭邻域都选择对方所在方向。故两侧每格的参与数均为同一个整数 s。四种方向对的参与数矩阵为对角 s、非对角 7−s。

若 s 非零，在 U 两个不同格间，分别经 V 的 b 个格作两步匹配。固定参与点，得到 b 个不同终点，因重合会产生四边形。终点也都参与，所以 s≥b。反向得 s≥a。若四种方向对均有边，则 s 和 7−s 都至少为 a 与 b 的最大值，故 a、b 至多为三。

因此只要一个圈半长至少四，它与每个其他圈的方向对应就由固定双射给出。若恰有两个圈，至少一个半长达到四，这个双射把分量分成两部且无跨部边。于是 112 点连通分量至少需要三个圈。

## English

In Paper 196 take cycles of half-lengths a and b with orientations U and V. Between any cell of U and any cell of V, the row matching bijects participants choosing the opposite specified orientation. Indeed each endpoint selects the orientation containing the other. The number s is therefore constant per cell on both sides. The two-by-two table has diagonal s and off-diagonal 7−s.

For positive s, choose two different cells in U. From a participating vertex route through each of the b cells in V to the other U cell. The b endpoints participate and are distinct by exclusion of quadrangles. Thus s≥b and by reversal s≥a. If all four pairs occur, both s and 7−s are at least the larger half-length, forcing a,b≤3.

A cycle of half-length at least four therefore uses a fixed orientation bijection with each other cycle. With only two cycles one has half-length at least four. The bijection separates two nonempty parts without cross edges. A connected component of size 112 needs at least three cycles.

## 形式化范围 · Formal scope

Lean 证明两步路的单射性及容量约束的整数推论。匹配域的大小与连通性论证见正文。 | Lean proves injectivity of the two-step routing and the integer bound. Matching domains and connectivity are justified in the text.

Lean 4.19.0 · Std · `lean Main.lean` · SHA-256 (Lean.zip) `112fc4892f5a3c7f9802087827d5ad99e3bccc75cb27ff774a0a0c84e85117a9`

Zijia Zhang 发起并指导研究。ChatGPT 协助推导、形式化与双语写作。工作稿未经同行评审。 Directed by Zijia Zhang with ChatGPT assistance in derivation, formalization and writing. Working note, not peer reviewed.
