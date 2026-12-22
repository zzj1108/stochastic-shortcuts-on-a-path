# VI　紧交换、平面与两种中心补全

**Tight exchanges, planes and two centre completions** · Zijia Zhang · 原稿 73–180 · 16 页 / pages per language

[中文 PDF](ZH.pdf) · [English PDF](EN.pdf) · [Lean](lean/) · [复现包 / Supplement](reproduce.zip) · [校验和 / SHA-256](SHA256SUMS) · [总目录 / Series](../README.md)

设 G 满足第 V 卷的摩尔图条件。对每个 400 点独立集 S，取外点的八邻域为线。每对点恰在一线上，每点过 57 条线。称对连线封闭的 57 点子集为平面。

**两集不同时，替换规模只能是 57 或至少 100。恰换 57 点的选择与平面一一对应。固定外部图后，中心若能以不同方式补回，则所有 400 个点束都必须一起被平面替换。**

Let G satisfy the Moore hypotheses of volume V. For any 400-point coclique S use the eight neighbours of each exterior vertex in S as a line. Each pair lies on exactly one line and each point on 57 lines. A plane is a 57-subset closed under joining pairs.

**Two distinct cocliques differ by replacing 57 or at least 100 points. Exchanges of size 57 correspond bijectively to planes. If the same exterior admits a different centre completion, all 400 point pencils must be replaced by planes together.**

## 核验范围与复现 / Verification

附录逐项对应历史原稿。各节区分书面论证、程序复算与形式化证明。附录的重放记录只描述原稿的检查范围。整合证明的实际假设与结论请查看下列源码和日志。

The appendix records the source drafts and their replay status. The Lean files below specify the precise scope of the integrated proofs. The working papers have not been peer reviewed. Research, formalization and writing assisted by ChatGPT.

- [Walk.lean](lean/Walk.lean) · [Walk.log](lean/Walk.log)
- [Coclique.lean](lean/Coclique.lean) · [Coclique.log](lean/Coclique.log)
- [Exchange.lean](lean/Exchange.lean) · [Exchange.log](lean/Exchange.log)

解压复现包后，在解压目录运行以下命令。使用 Lean 4.19.0、Python 3.11 或更高版本。重建 PDF 需要 PyMuPDF 1.26.6 及 DejaVu 字体。第 IV 卷的程序另需 SymPy 1.14.0。

Extract the supplement. Use Lean 4.19.0 and Python 3.11+. The optional PDF build uses PyMuPDF 1.26.6 and DejaVu fonts. The examples in V–XIII share small graph tests and arithmetic checks. 

~~~sh
python check.py
python check.py --lean --examples
python check.py --pdf
~~~
