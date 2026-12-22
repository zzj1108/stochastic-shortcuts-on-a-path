# XI　五圈、六圈与彼得森副本计数

**Counting Petersen copies through pentagons and hexagons** · Zijia Zhang · 原稿 401–480 · 13 页 / pages per language

[中文 PDF](ZH.pdf) · [English PDF](EN.pdf) · [Lean](lean/) · [复现包 / Supplement](reproduce.zip) · [校验和 / SHA-256](SHA256SUMS) · [总目录 / Series](../README.md)

假设 G 是 57 度直径二摩尔图。圈均无向，不区分起点。记 P 为无标号彼得森副本数。把非邻接异点对的唯一共同邻点称为中心。

**G 有 2662660000 个六圈。其中恰有 10P 个六圈的三组对顶点中心拥有共同邻点。于是 P≤266266000。五圈计数独立给出相同上界。**

Let G be a degree-57 diameter-two Moore graph. Count undirected cycles without a base point. Let P count unlabelled Petersen copies. The centre of a nonedge is the unique common neighbour of its two distinct endpoints.

**G has 2662660000 hexagons. Exactly 10P have a common neighbour of the three opposite-pair centres. Thus P≤266266000. Counting pentagons gives the same bound independently.**

## 核验范围与复现 / Verification

附录逐项对应历史原稿。各节区分书面论证、程序复算与形式化证明。附录的重放记录只描述原稿的检查范围。整合证明的实际假设与结论请查看下列源码和日志。

The appendix records the source drafts and their replay status. The Lean files below specify the precise scope of the integrated proofs. The working papers have not been peer reviewed. Research, formalization and writing assisted by ChatGPT.

- [Source461.lean](lean/Source461.lean) · [Source461.log](lean/Source461.log)
- [Source480.lean](lean/Source480.lean) · [Source480.log](lean/Source480.log)

解压复现包后，在解压目录运行以下命令。使用 Lean 4.19.0、Python 3.11 或更高版本。重建 PDF 需要 PyMuPDF 1.26.6 及 DejaVu 字体。第 IV 卷的程序另需 SymPy 1.14.0。

Extract the supplement. Use Lean 4.19.0 and Python 3.11+. The optional PDF build uses PyMuPDF 1.26.6 and DejaVu fonts. The examples in V–XIII share small graph tests and arithmetic checks. 

~~~sh
python check.py
python check.py --lean --examples
python check.py --pdf
~~~
