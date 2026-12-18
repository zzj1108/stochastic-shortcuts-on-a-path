# 49　摩尔图匹配故障下的全距离分布

**Distance distributions after matching failures in Moore graphs**

Zijia Zhang · Stochastic Shortcuts on a Path, XLIX · 18 December 2026

[中文 PDF](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/main/matchingloss/papers/Matching_ZH.pdf) · [English PDF](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/main/matchingloss/papers/Matching_EN.pdf) · [Lean](MatchingMain.lean) · [核验记录](build-log.txt) · [完整证明包](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/raw/refs/heads/main/matchingloss/Matching_Lean4.zip) · [复算](checks/check.py)

直径二摩尔图中删去 m 条互不共端点的边，m 小于度数 k。所有有序异点对的距离分布只取决于 k 和 m，与匹配的位置无关。另给出任意少于 k 条失效边时的逐点距离判据。

For a matching of size m smaller than the degree k, all four distance counts are independent of the matching's position. The pointwise distance rule applies to arbitrary failure sets of size below k.

Lean 4.19.0 · `Moore.distances` · `Moore.histogram` · `Moore.matching_counts`

## 复现 · Reproduction

从解压后的 matchingloss 目录执行下列命令。请安装 elan、Git 和 Python 3.10 或更新版本。首次构建需要联网获取 Mathlib 缓存。使用空构建目录可以从源文件重新核验全部模块。复用同一目录可在中断后继续。

Run in the extracted matchingloss directory with elan, Git and Python 3.10 or newer. Lean 4.19.0 and Mathlib v4.19.0 are pinned. Use an empty proof directory for a clean check. Lower the job count if memory is limited.

~~~sh
sha256sum -c SHA256SUMS
python3 -B checks/check.py
lake exe cache get
lake env python3 verify.py --jobs 4 --build-dir .proof
~~~

另附 Typst 源文件。PDF 可在页面顶部单独下载。Rebuild the PDFs using Typst 0.15.2 with Libertinus Serif, Liberation Sans, DejaVu Sans Mono and Noto Serif/Sans CJK SC.

~~~sh
cd papers
typst compile zh.typ Matching_ZH.pdf
typst compile en.typ Matching_EN.pdf
~~~

Zijia Zhang 发起并指导研究。ChatGPT 协助推导、计算、形式化与双语写作。工作稿未经同行评审，不主张优先权。

Zijia Zhang initiated and directed the project. ChatGPT assisted with derivations, calculations, formalization and bilingual drafting. This working manuscript has not been peer reviewed and makes no priority claim.
