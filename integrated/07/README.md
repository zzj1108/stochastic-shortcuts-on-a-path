# VII　外部图的谱分解与边界恢复

**Spectral decomposition and boundary recovery** · Zijia Zhang · 原稿 181–252 · 13 页 / pages per language

[中文 PDF](ZH.pdf) · [English PDF](EN.pdf) · [Lean](lean/) · [复现包 / Supplement](reproduce.zip) · [校验和 / SHA-256](SHA256SUMS) · [总目录 / Series](../README.md)

删去一个 400 点独立集。设剩余邻接矩阵为 A，删去部分至外部的关联矩阵为 B。给定 A 之后，补回中心就是为一个已知的对称矩阵寻找合适的零一分解。

**外部谱为 49、−1、7、−8，重数分别为 1、399、1330、1120。若有第二种中心补全，两套关联矩阵之间唯一的线性变换为正交变换，最小公共分母恰为 56。**

Delete a 400-point coclique. Let A denote the remaining adjacency and B the incidence from deleted to remaining vertices. Restoring the centre for a fixed A requires a suitable binary factorization of a known symmetric matrix.

**The exterior eigenvalues 49, −1, 7 and −8 have multiplicities 1, 399, 1330 and 1120. If a second centre completion exists, the unique linear map between the two incidences is orthogonal with least common denominator 56.**

## 核验范围与复现 / Verification

附录逐项对应历史原稿。各节区分书面论证、程序复算与形式化证明。附录的重放记录只描述原稿的检查范围。整合证明的实际假设与结论请查看下列源码和日志。

The appendix records the source drafts and their replay status. The Lean files below specify the precise scope of the integrated proofs. The working papers have not been peer reviewed. Research, formalization and writing assisted by ChatGPT.

- [Transfer.lean](lean/Transfer.lean) · [Transfer.log](lean/Transfer.log)
- [Lattice.lean](lean/Lattice.lean) · [Lattice.log](lean/Lattice.log)
- [Project.lean](lean/Project.lean) · [Project.log](lean/Project.log)

解压复现包后，在解压目录运行以下命令。使用 Lean 4.19.0、Python 3.11 或更高版本。重建 PDF 需要 PyMuPDF 1.26.6 及 DejaVu 字体。第 IV 卷的程序另需 SymPy 1.14.0。

Extract the supplement. Use Lean 4.19.0 and Python 3.11+. The optional PDF build uses PyMuPDF 1.26.6 and DejaVu fonts. The examples in V–XIII share small graph tests and arithmetic checks. Use python check.py --cases for all 32 exact-cover instances in §4. This optional replay is CPU intensive. The geometric reduction is a separate argument.

~~~sh
python check.py
python check.py --lean --examples
python check.py --pdf
~~~

第 252 稿的 32 个实例另用 python check.py --cases 重算。几何到实例的归约依赖书面证明与原始数据。
