# 85　四步紧交换重复使用同一点

**A repeated vertex in four tight exchanges**

Zijia Zhang · Stochastic Shortcuts on a Path, LXXXV · 18 December 2026

[中文 PDF](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/main/trade-grid/papers/Grid_ZH.pdf) · [English PDF](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/main/trade-grid/papers/Grid_EN.pdf) · [Lean](GridMain.lean) · [核验记录](build-log.txt) · [完整证明包](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/raw/refs/heads/main/trade-grid/Grid_Lean4.zip) · [复算](checks/check.py)

设五个 400 点独立集在假设的 57 度摩尔图中依次作紧交换且不立即折返。首、中、末三项必有一个共同点，同时避开第二和第四项。这个点唯一。

Consider five independent 400-sets in a hypothetical degree-57 Moore graph joined by tight exchanges without immediate reversal. Exactly one point occurs in the first, middle and last sets while avoiding the second and fourth.

连续五项中有唯一的点按 1、0、1、0、1 出现。证明使用两步邻点损失界与唯一公共邻点条件。

Lean 4.19.0 · `Trade.Four.sizes`, `Trade.Four.repeatPoint`. This does not construct a four-step walk.

## 复现 · Reproduction

从解压后的 trade-grid 目录执行下列命令。请安装 elan、Git 和 Python 3.10 或更新版本。首次构建需要联网获取 Mathlib 缓存。使用空构建目录可以从源文件重新核验全部模块。复用同一目录可在中断后继续。

Run in the extracted trade-grid directory with elan, Git and Python 3.10 or newer. Lean 4.19.0 and Mathlib v4.19.0 are pinned. Use an empty proof directory for a clean check. Lower the job count if memory is limited.

~~~sh
sha256sum -c SHA256SUMS
python3 -B checks/check.py
lake exe cache get
lake env python3 verify.py --jobs 4 --build-dir .proof
~~~

另附 Typst 源文件。PDF 可在页面顶部单独下载。Rebuild the PDFs using Typst 0.15.2 with Libertinus Serif, Liberation Sans, DejaVu Sans Mono and Noto Serif/Sans CJK SC.

~~~sh
cd papers
typst compile zh.typ Grid_ZH.pdf
typst compile en.typ Grid_EN.pdf
~~~

Zijia Zhang 发起并指导研究。ChatGPT 协助推导、计算、形式化与双语写作。工作稿未经同行评审，不主张优先权。

Zijia Zhang initiated and directed the project. ChatGPT assisted with derivations, calculations, formalization and bilingual drafting. This working manuscript has not been peer reviewed and makes no priority claim.
