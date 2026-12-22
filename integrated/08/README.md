# VIII　四百点设计的平面缺数与投影

**Plane defects and projections in designs on 400 points** · Zijia Zhang · 原稿 253–300 · 10 页 / pages per language

[中文 PDF](ZH.pdf) · [English PDF](EN.pdf) · [Lean](lean/) · [复现包 / Supplement](reproduce.zip) · [校验和 / SHA-256](SHA256SUMS) · [总目录 / Series](../README.md)

只给定 400 个点和一族八点线，每对异点恰在一条线上。称对连线封闭的 57 点集为平面，记其总数为 P。本卷不要求在 2850 条线上赋予外部邻接关系。

**定理　P=400 或 P≤302。这两个端点在点线设计中均可实现。构造只给出关联结构，能否再配上摩尔图所需的外部邻接是另一问题。**

Take 400 points with eight-point lines covering every pair exactly once. A plane is a 57-subset closed under joins. Let P count all planes. No exterior adjacency on the 2850 lines is assumed.

**Theorem. Either P=400 or P≤302. Both endpoints occur for incidence designs. Whether an appropriate Moore exterior can be added is a separate question.**

## 核验范围与复现 / Verification

附录逐项对应历史原稿。各节区分书面论证、程序复算与形式化证明。附录的重放记录只描述原稿的检查范围。整合证明的实际假设与结论请查看下列源码和日志。

The appendix records the source drafts and their replay status. The Lean files below specify the precise scope of the integrated proofs. The working papers have not been peer reviewed. Research, formalization and writing assisted by ChatGPT.

- [Source253.lean](lean/Source253.lean) · [Source253.log](lean/Source253.log)
- [Source300.lean](lean/Source300.lean) · [Source300.log](lean/Source300.log)

解压复现包后，在解压目录运行以下命令。使用 Lean 4.19.0、Python 3.11 或更高版本。重建 PDF 需要 PyMuPDF 1.26.6 及 DejaVu 字体。第 IV 卷的程序另需 SymPy 1.14.0。

Extract the supplement. Use Lean 4.19.0 and Python 3.11+. The optional PDF build uses PyMuPDF 1.26.6 and DejaVu fonts. The examples in V–XIII share small graph tests and arithmetic checks. 

~~~sh
python check.py
python check.py --lean --examples
python check.py --pdf
~~~
