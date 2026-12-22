# XIII　五圈着色的缺额与 542 点门槛

**Colour deficits on a pentagon and the 542-point threshold** · Zijia Zhang · 原稿 541–580 · 10 页 / pages per language

[中文 PDF](ZH.pdf) · [English PDF](EN.pdf) · [Lean](lean/) · [复现包 / Supplement](reproduce.zip) · [校验和 / SHA-256](SHA256SUMS) · [总目录 / Series](../README.md)

假设 57 度直径二摩尔图中指定一个五圈。每个圈点另有 55 个外邻点，构成一组外层点。将每组均分为五色，每色十一点，并要求所有外层之间的边保色。余下 2970 个远点在每组各有一个邻点。

**定理　若至少 542 个远点看见的五点同色，则这样的远点恰有 550 个，每色 110 个。其余 2420 个远点各见五色一次。五个单色块的内部边数相同且各至多十四条。**

Mark a pentagon in a degree-57 diameter-two Moore graph. Each core vertex has 55 other neighbours forming one rim group. Colour each group in five equal classes of eleven and require every edge within the rim to preserve colour. Each of the 2970 far vertices has one neighbour per group.

**Theorem. If at least 542 far vertices see five neighbours of one colour, exactly 550 do, with 110 per colour. Each of the remaining 2420 sees every colour once. The five monochromatic blocks have equal internal edge counts, at most fourteen each.**

## 核验范围与复现 / Verification

附录逐项对应历史原稿。各节区分书面论证、程序复算与形式化证明。附录的重放记录只描述原稿的检查范围。整合证明的实际假设与结论请查看下列源码和日志。

The appendix records the source drafts and their replay status. The Lean files below specify the precise scope of the integrated proofs. The working papers have not been peer reviewed. Research, formalization and writing assisted by ChatGPT.

- [Main.lean](lean/Main.lean) · [Main.log](lean/Main.log)
- [FromRim.lean](lean/FromRim.lean) · [FromRim.log](lean/FromRim.log)
- [Threshold.lean](lean/Threshold.lean) · [Threshold.log](lean/Threshold.log)

解压复现包后，在解压目录运行以下命令。使用 Lean 4.19.0、Python 3.11 或更高版本。重建 PDF 需要 PyMuPDF 1.26.6 及 DejaVu 字体。第 IV 卷的程序另需 SymPy 1.14.0。

Extract the supplement. Use Lean 4.19.0 and Python 3.11+. The optional PDF build uses PyMuPDF 1.26.6 and DejaVu fonts. The examples in V–XIII share small graph tests and arithmetic checks. The theorem from542 assumes LocalData on a graph satisfying the Moore equations. The threshold is sufficient. Attainment at 541 remains undecided.

~~~sh
python check.py
python check.py --lean --examples
python check.py --pdf
~~~
