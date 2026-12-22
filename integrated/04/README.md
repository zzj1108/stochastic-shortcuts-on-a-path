# IV　三捷径的局部相变与开通预算

**A local transition and probability budgets for shortcuts** · Zijia Zhang · 原稿 13–42 · 9 页 / pages per language

[中文 PDF](ZH.pdf) · [English PDF](EN.pdf) · [Lean](lean/) · [复现包 / Supplement](reproduce.zip) · [校验和 / SHA-256](SHA256SUMS) · [总目录 / Series](../README.md)

在单位区间上先布置双向免费捷径，观察哪些标签开通，再让两独立均匀点按最短路通行。平均成本为距离在单位正方形上的积分再对开通状态取期望。下文的两种优化分别固定共同概率和固定边际概率之和。

**第一个结果是严格局部的。在两个明确给出的四维坐标盒中优化，所得成本曲线只有一次交叉。第二个结果对任意有限条捷径成立。总预算至多为一时，多开一条的平均代价至少为 1/30，基准为同样预算的互斥最优方案。**

Place free bidirectional chords on the unit interval. Observe the open labels before routing between two independent uniform points. Average distance is integrated over the unit square and then averaged over states. We study two choices of constraint, a common probability and a fixed sum of marginal probabilities.

**Our first result is local. Optimizing over two specified four-dimensional boxes gives exactly one crossing. Our second applies to any finite number of chords. With budget at most one, the excess over an optimal exclusive law is at least 1/30 per expected opening beyond the first.**

## 核验范围与复现 / Verification

附录逐项对应历史原稿。各节区分书面论证、程序复算与形式化证明。附录的重放记录只描述原稿的检查范围。整合证明的实际假设与结论请查看下列源码和日志。

The appendix records the source drafts and their replay status. The Lean files below specify the precise scope of the integrated proofs. The working papers have not been peer reviewed. Research, formalization and writing assisted by ChatGPT.

- [Endpoint.lean](lean/Endpoint.lean) · [Endpoint.log](lean/Endpoint.log)

解压复现包后，在解压目录运行以下命令。使用 Lean 4.19.0、Python 3.11 或更高版本。重建 PDF 需要 PyMuPDF 1.26.6 及 DejaVu 字体。第 IV 卷的程序另需 SymPy 1.14.0。

Extract the supplement. Use Lean 4.19.0 and Python 3.11+. The optional PDF build uses PyMuPDF 1.26.6 and DejaVu fonts. The examples in V–XIII share small graph tests and arithmetic checks. The interval proof uses SymPy 1.14.0. The global localization claimed in draft 31 remains open here.

~~~sh
python check.py
python check.py --lean --examples
python check.py --pdf
~~~
