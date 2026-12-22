# XII　指定子图下的摩尔补全方程

**Moore completion equations for marked subgraphs** · Zijia Zhang · 原稿 481–540 · 11 页 / pages per language

[中文 PDF](ZH.pdf) · [English PDF](EN.pdf) · [Lean](lean/) · [复现包 / Supplement](reproduce.zip) · [校验和 / SHA-256](SHA256SUMS) · [总目录 / Series](../README.md)

若从假设中的图删去一部分顶点，余图必须记录哪些两步路已经消失。把这些缺口组成矩阵，既能检查必要条件，也能在给定标记结构时反向验证补全。

**给定余图和候选边界，三个分块等式给出充要检验。对删去根及其邻域的情形，只需识别 57 个等大块。对指定五圈，给出已选线分解下恢复外层邻接并逐项验回的程序。**

After deleting part of a hypothetical graph, the remainder must record which two-step routes disappeared. A matrix of these deficits provides necessary tests and permits a converse verification for specified marked structures.

**Three block equations suffice and are necessary for a proposed boundary. Deleting a root and its neighbourhood requires recognizing 57 equal blocks. At a marked pentagon we recover rim adjacency for a selected line decomposition and verify the completion entrywise.**

## 核验范围与复现 / Verification

附录逐项对应历史原稿。各节区分书面论证、程序复算与形式化证明。附录的重放记录只描述原稿的检查范围。整合证明的实际假设与结论请查看下列源码和日志。

The appendix records the source drafts and their replay status. The Lean files below specify the precise scope of the integrated proofs. The working papers have not been peer reviewed. Research, formalization and writing assisted by ChatGPT.

- [Completion.lean](lean/Completion.lean) · [Completion.log](lean/Completion.log)
- [Source481.lean](lean/Source481.lean) · [Source481.log](lean/Source481.log)
- [Source540.lean](lean/Source540.lean) · [Source540.log](lean/Source540.log)

解压复现包后，在解压目录运行以下命令。使用 Lean 4.19.0、Python 3.11 或更高版本。重建 PDF 需要 PyMuPDF 1.26.6 及 DejaVu 字体。第 IV 卷的程序另需 SymPy 1.14.0。

Extract the supplement. Use Lean 4.19.0 and Python 3.11+. The optional PDF build uses PyMuPDF 1.26.6 and DejaVu fonts. The examples in V–XIII share small graph tests and arithmetic checks. 

~~~sh
python check.py
python check.py --lean --examples
python check.py --pdf
~~~
