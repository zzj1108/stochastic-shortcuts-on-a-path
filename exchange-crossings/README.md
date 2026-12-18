# 98　五十六个八点块的唯一补块

**The unique missing block among 56 eight-point blocks**

Zijia Zhang · Stochastic Shortcuts on a Path, XCVIII · 18 December 2026

[中文 PDF](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/main/exchange-crossings/papers/Crossings_ZH.pdf) · [English PDF](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/main/exchange-crossings/papers/Crossings_EN.pdf) · [Lean](CrossingsMain.lean) · [核验记录](build-log.txt) · [完整证明包](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/raw/refs/heads/main/exchange-crossings/Crossings_Lean4.zip) · [复算](checks/check.py)

在假设的 57 度摩尔图中，若 56 个紧邻集都删除基点集的同一点，则其邻域中的 56 个八点块有唯一的八点补块。该结论先在局部成立，补块能否对应完整独立集需要另外证明。

Suppose 56 tight neighbors delete a common point in a hypothetical degree-57 Moore graph. The resulting 56 blocks of eight in its neighborhood have a unique completing eight-set. Extending this local block to a full independent set is a separate question.

56 个已有块给出八个七次点和 49 个八次点。前者组成唯一补块。Lean 验证次数、大小和交数，唯一性见正文。

Lean 4.19.0 · `Trade.Family97.square98`, `Trade.Family97.range98`, `Trade.Family97.missing98`.

## 复现 · Reproduction

从解压后的 exchange-crossings 目录执行下列命令。请安装 elan、Git 和 Python 3.10 或更新版本。首次构建需要联网获取 Mathlib 缓存。使用空构建目录可以从源文件重新核验全部模块。复用同一目录可在中断后继续。

Run in the extracted exchange-crossings directory with elan, Git and Python 3.10 or newer. Lean 4.19.0 and Mathlib v4.19.0 are pinned. Use an empty proof directory for a clean check. Lower the job count if memory is limited.

~~~sh
sha256sum -c SHA256SUMS
python3 -B checks/check.py
lake exe cache get
lake env python3 verify.py --jobs 4 --build-dir .proof
~~~

另附 Typst 源文件。PDF 可在页面顶部单独下载。Rebuild the PDFs using Typst 0.15.2 with Libertinus Serif, Liberation Sans, DejaVu Sans Mono and Noto Serif/Sans CJK SC.

~~~sh
cd papers
typst compile zh.typ Crossings_ZH.pdf
typst compile en.typ Crossings_EN.pdf
~~~

Zijia Zhang 发起并指导研究。ChatGPT 协助推导、计算、形式化与双语写作。工作稿未经同行评审，不主张优先权。

Zijia Zhang initiated and directed the project. ChatGPT assisted with derivations, calculations, formalization and bilingual drafting. This working manuscript has not been peer reviewed and makes no priority claim.
