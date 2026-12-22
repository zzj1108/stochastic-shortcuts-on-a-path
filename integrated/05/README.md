# V　从最短路到摩尔图的独立集

**From shortest paths to cocliques in Moore graphs** · Zijia Zhang · 原稿 43–72 · 9 页 / pages per language

[中文 PDF](ZH.pdf) · [English PDF](EN.pdf) · [Lean](lean/) · [复现包 / Supplement](reproduce.zip) · [校验和 / SHA-256](SHA256SUMS) · [总目录 / Series](../README.md)

取有限连通简单图，距离和对无序异点对计数。给每条非边分别添一条单位边，若收益恒为一，图的直径至多为二。由此进入度数受限时的最大阶问题。

**定理　假设存在 3250 点、最大度 57、直径二的图。它的独立集至多含 400 点。若达到 400，每个外点恰有 8 个邻点在集中。**

Consider a finite connected simple graph. Sum distances over unordered distinct pairs. If inserting any single missing unit edge always saves exactly one, the diameter is at most two. This leads to the maximum order at bounded degree.

**Theorem. In any diameter-two graph of order 3250 and maximum degree 57, a coclique has at most 400 points. At equality every outside vertex has exactly eight neighbours inside.**

## 核验范围与复现 / Verification

附录逐项对应历史原稿。各节区分书面论证、程序复算与形式化证明。附录的重放记录只描述原稿的检查范围。整合证明的实际假设与结论请查看下列源码和日志。

The appendix records the source drafts and their replay status. The Lean files below specify the precise scope of the integrated proofs. The working papers have not been peer reviewed. Research, formalization and writing assisted by ChatGPT.

- [Walk.lean](lean/Walk.lean) · [Walk.log](lean/Walk.log)
- [Coclique.lean](lean/Coclique.lean) · [Coclique.log](lean/Coclique.log)
- [Near.lean](lean/Near.lean) · [Near.log](lean/Near.log)
- [Deletion.lean](lean/Deletion.lean) · [Deletion.log](lean/Deletion.log)

解压复现包后，在解压目录运行以下命令。使用 Lean 4.19.0、Python 3.11 或更高版本。重建 PDF 需要 PyMuPDF 1.26.6 及 DejaVu 字体。第 IV 卷的程序另需 SymPy 1.14.0。

Extract the supplement. Use Lean 4.19.0 and Python 3.11+. The optional PDF build uses PyMuPDF 1.26.6 and DejaVu fonts. The examples in V–XIII share small graph tests and arithmetic checks. Sections 4–5 include the 399 and 401 results. Near.add399 and Near.deletion401 are stated using graph assumptions, with directed counts for internal edges.

~~~sh
python check.py
python check.py --lean --examples
python check.py --pdf
~~~
