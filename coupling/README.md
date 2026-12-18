# 39　允许相关开通时随机捷径的最优联合分布

**Optimal joint activation laws for stochastic shortcuts**

Zijia Zhang · Stochastic Shortcuts on a Path, XXXIX · 18 December 2026

[中文 PDF](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/main/coupling/papers/Coupling_ZH.pdf) · [English PDF](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/main/coupling/papers/Coupling_EN.pdf) · [Lean](CouplingMain.lean) · [核验记录](build-log.txt) · [完整证明包](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/raw/refs/heads/main/coupling/Coupling_Lean4.zip) · [复算](checks/check.py)

给定任意有限条免费捷径的开通概率，总和不超过 1，允许相关开通和端点重合。最优的开通集合分布唯一。每次至多开通一条，每条正概率捷径都位于同一个单边最优位置。相对于最小值，平均距离的增量至少是多余开通次数的期望除以 30。

When dependence is free and the prescribed marginal rates sum to at most one, the unique optimal law on open sets is mutually exclusive. Every positive-rate shortcut must occupy the single-edge optimum. The excess cost is at least one thirtieth of the expected number of openings beyond the first.

Lean 4.19.0 · `Coupling39.lower` · `Coupling39.optimal_iff` · `Coupling39.exclusive`

## 复现 · Reproduction

从解压后的 coupling 目录执行下列命令。请安装 elan、Git 和 Python 3.10 或更新版本。首次构建需要联网获取 Mathlib 缓存。使用空构建目录可以从源文件重新核验全部模块。复用同一目录可在中断后继续。

Run in the extracted coupling directory with elan, Git and Python 3.10 or newer. Lean 4.19.0 and Mathlib v4.19.0 are pinned. Use an empty proof directory for a clean check. Lower the job count if memory is limited.

~~~sh
sha256sum -c SHA256SUMS
python3 -B checks/check.py
lake exe cache get
lake env python3 verify.py --jobs 4 --build-dir .proof
~~~

另附 Typst 源文件。PDF 可在页面顶部单独下载。Rebuild the PDFs using Typst 0.15.2 with Libertinus Serif, Liberation Sans, DejaVu Sans Mono and Noto Serif/Sans CJK SC.

~~~sh
cd papers
typst compile zh.typ Coupling_ZH.pdf
typst compile en.typ Coupling_EN.pdf
~~~

Zijia Zhang 发起并指导研究。ChatGPT 协助推导、计算、形式化与双语写作。工作稿未经同行评审，不主张优先权。

Zijia Zhang initiated and directed the project. ChatGPT assisted with derivations, calculations, formalization and bilingual drafting. This working manuscript has not been peer reviewed and makes no priority claim.
