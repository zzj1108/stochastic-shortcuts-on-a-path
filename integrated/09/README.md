# IX　分支闭路群与锐传递障碍

**Branch holonomy and sharply transitive sets** · Zijia Zhang · 原稿 301–351 · 10 页 / pages per language

[中文 PDF](ZH.pdf) · [English PDF](EN.pdf) · [Lean](lean/) · [复现包 / Supplement](reproduce.zip) · [校验和 / SHA-256](SHA256SUMS) · [总目录 / Series](../README.md)

固定假设中的 57 度摩尔图的一点为根。每支有 56 个叶点，支间为完美匹配。沿闭路复合匹配所得的置换生成闭路群。我们研究它在一支上的作用，不需要存在原图自同构。

**闭路群传递且本原。去掉常数后，任意复不变子空间的维数都被五整除。该群还必须容纳一个 56 元锐传递集，即对每一对输入和目标恰有一员实现指定映射。**

Root a hypothetical degree-57 Moore graph at a vertex. Each branch has 56 leaves and branch pairs carry perfect matchings. Composing along closed walks generates a holonomy group on one branch. No automorphisms of the original graph are required.

**The group is transitive and primitive. Every invariant complex subspace in the zero-sum space has dimension divisible by five. The group must contain a sharply transitive set of size 56, with one map taking each input to each target.**

## 核验范围与复现 / Verification

附录逐项对应历史原稿。各节区分书面论证、程序复算与形式化证明。附录的重放记录只描述原稿的检查范围。整合证明的实际假设与结论请查看下列源码和日志。

The appendix records the source drafts and their replay status. The Lean files below specify the precise scope of the integrated proofs. The working papers have not been peer reviewed. Research, formalization and writing assisted by ChatGPT.

- [Source301.lean](lean/Source301.lean) · [Source301.log](lean/Source301.log)
- [Source351.lean](lean/Source351.lean) · [Source351.log](lean/Source351.log)

解压复现包后，在解压目录运行以下命令。使用 Lean 4.19.0、Python 3.11 或更高版本。重建 PDF 需要 PyMuPDF 1.26.6 及 DejaVu 字体。第 IV 卷的程序另需 SymPy 1.14.0。

Extract the supplement. Use Lean 4.19.0 and Python 3.11+. The optional PDF build uses PyMuPDF 1.26.6 and DejaVu fonts. The examples in V–XIII share small graph tests and arithmetic checks. NoCompletion in Source351 is a hypothesis. The finite search itself is outside this Lean proof.

~~~sh
python check.py
python check.py --lean --examples
python check.py --pdf
~~~
