# X　三角奇偶与真实匹配的边界

**Triangle parity and the boundary of genuine matchings** · Zijia Zhang · 原稿 352–400 · 10 页 / pages per language

[中文 PDF](ZH.pdf) · [English PDF](EN.pdf) · [Lean](lean/) · [复现包 / Supplement](reproduce.zip) · [校验和 / SHA-256](SHA256SUMS) · [总目录 / Series](../README.md)

固定一个根，把每条分支匹配的置换奇偶写成二元域中的一个数。逆置换同号，得到 57 点完全图上的对称标号 b，对角置零。沿闭路的置换奇偶等于各边标号之和。

**三角奇偶恰好决定换标等价类，每类有唯一逐行偶的代表。要把标号提升为真正的匹配，还须保持短路唯一性。由此可对每条改边给出一个涉及实际叶点的必要不等式。**

At a fixed root record the parity of each branch matching over the binary field. Inverses have the same parity, giving a symmetric labelling b of the complete graph on 57 points, with diagonal zero. Loop parity is the sum of the edge labels.

**Triangle parities determine exactly the switching class. Each class has a unique representative with even rows. Lifting signs to real matchings also requires uniqueness of short routes, forcing a necessary inequality on actual leaves at each changed edge.**

## 核验范围与复现 / Verification

附录逐项对应历史原稿。各节区分书面论证、程序复算与形式化证明。附录的重放记录只描述原稿的检查范围。整合证明的实际假设与结论请查看下列源码和日志。

The appendix records the source drafts and their replay status. The Lean files below specify the precise scope of the integrated proofs. The working papers have not been peer reviewed. Research, formalization and writing assisted by ChatGPT.

- [Switch.lean](lean/Switch.lean) · [Switch.log](lean/Switch.log)
- [Source381.lean](lean/Source381.lean) · [Source381.log](lean/Source381.log)

解压复现包后，在解压目录运行以下命令。使用 Lean 4.19.0、Python 3.11 或更高版本。重建 PDF 需要 PyMuPDF 1.26.6 及 DejaVu 字体。第 IV 卷的程序另需 SymPy 1.14.0。

Extract the supplement. Use Lean 4.19.0 and Python 3.11+. The optional PDF build uses PyMuPDF 1.26.6 and DejaVu fonts. The examples in V–XIII share small graph tests and arithmetic checks. 

~~~sh
python check.py
python check.py --lean --examples
python check.py --pdf
~~~
