# 74　紧交换决定的三集交叠公式

**Triple intersections across a tight exchange**

Zijia Zhang · Stochastic Shortcuts on a Path, LXXIV · 18 December 2026

[中文 PDF](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/main/tripleoverlap/papers/Triple_ZH.pdf) · [English PDF](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/main/tripleoverlap/papers/Triple_EN.pdf) · [Lean](TripleMain.lean) · [核验记录](build-log.txt) · [完整证明包](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/raw/refs/heads/main/tripleoverlap/Triple_Lean4.zip) · [复算](checks/check.py)

在假设的 57 度摩尔图中，把两个 400 点独立集相差 57 点的情形称为紧交换。任一第三集与交换两侧的距离决定了三集各区域的大小。

Call a change of 57 points between independent 400-sets in a hypothetical degree-57 Moore graph a tight exchange. Distances from a third such set to the two ends determine every region of the triple.

若 T 和 R 是 S 的不同紧邻集，它们的新增部分恰交于一点，删除部分恰交于八点，两集距离为 105。

Lean 4.19.0 · `Trade.transport`, `Trade.census`, `Trade.wedge`. The script checks the degree-seven analogue for 150,000 ordered triples.

## 复现 · Reproduction

从解压后的 tripleoverlap 目录执行下列命令。请安装 elan、Git 和 Python 3.10 或更新版本。首次构建需要联网获取 Mathlib 缓存。使用空构建目录可以从源文件重新核验全部模块。复用同一目录可在中断后继续。

Run in the extracted tripleoverlap directory with elan, Git and Python 3.10 or newer. Lean 4.19.0 and Mathlib v4.19.0 are pinned. Use an empty proof directory for a clean check. Lower the job count if memory is limited.

~~~sh
sha256sum -c SHA256SUMS
python3 -B checks/check.py
lake exe cache get
lake env python3 verify.py --jobs 4 --build-dir .proof
~~~

另附 Typst 源文件。PDF 可在页面顶部单独下载。Rebuild the PDFs using Typst 0.15.2 with Libertinus Serif, Liberation Sans, DejaVu Sans Mono and Noto Serif/Sans CJK SC.

~~~sh
cd papers
typst compile zh.typ Triple_ZH.pdf
typst compile en.typ Triple_EN.pdf
~~~

Zijia Zhang 发起并指导研究。ChatGPT 协助推导、计算、形式化与双语写作。工作稿未经同行评审，不主张优先权。

Zijia Zhang initiated and directed the project. ChatGPT assisted with derivations, calculations, formalization and bilingual drafting. This working manuscript has not been peer reviewed and makes no priority claim.
