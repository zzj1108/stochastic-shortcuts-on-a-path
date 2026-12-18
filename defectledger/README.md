# 44　两步路径的重叠、缺失与度数亏损

**Overlap, missing pairs and degree deficits in two-step neighborhoods**

Zijia Zhang · Stochastic Shortcuts on a Path, XLIV · 18 December 2026

[中文 PDF](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/main/defectledger/papers/Defect_ZH.pdf) · [English PDF](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/main/defectledger/papers/Defect_EN.pdf) · [Lean](DefectMain.lean) · [核验记录](build-log.txt) · [完整证明包](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/raw/refs/heads/main/defectledger/Defect_Lean4.zip) · [复算](checks/check.py)

对最大度不超过 k 的有限简单图，逐点分解两步内不可达的点数。缺失量由总规模、局部度数亏损和重复到达共同决定。若有 3250 个顶点、最大度至多 57，且每次补一条缺边对有序距离和的收益为 2，则每点度数恰为 57，相邻点无公共邻点，非相邻异点恰有一个公共邻点。

A row identity separates missing two-step destinations, overlapping routes and degree slack. At the Moore bound, the response test of Paper 43 forces exact local structure. This conditional criterion does not decide existence.

Lean 4.19.0 · `Horizon.balance` · `Horizon.saturation` · `Horizon.test57`

## 复现 · Reproduction

从解压后的 defectledger 目录执行下列命令。请安装 elan、Git 和 Python 3.10 或更新版本。首次构建需要联网获取 Mathlib 缓存。使用空构建目录可以从源文件重新核验全部模块。复用同一目录可在中断后继续。

Run in the extracted defectledger directory with elan, Git and Python 3.10 or newer. Lean 4.19.0 and Mathlib v4.19.0 are pinned. Use an empty proof directory for a clean check. Lower the job count if memory is limited.

~~~sh
sha256sum -c SHA256SUMS
python3 -B checks/check.py
lake exe cache get
lake env python3 verify.py --jobs 4 --build-dir .proof
~~~

另附 Typst 源文件。PDF 可在页面顶部单独下载。Rebuild the PDFs using Typst 0.15.2 with Libertinus Serif, Liberation Sans, DejaVu Sans Mono and Noto Serif/Sans CJK SC.

~~~sh
cd papers
typst compile zh.typ Defect_ZH.pdf
typst compile en.typ Defect_EN.pdf
~~~

Zijia Zhang 发起并指导研究。ChatGPT 协助推导、计算、形式化与双语写作。工作稿未经同行评审，不主张优先权。

Zijia Zhang initiated and directed the project. ChatGPT assisted with derivations, calculations, formalization and bilingual drafting. This working manuscript has not been peer reviewed and makes no priority claim.
