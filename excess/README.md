# 36　三条随机捷径的等分极值与超单位概率预算

**Equal allocation for three stochastic shortcuts beyond unit budget**

Zijia Zhang · Stochastic Shortcuts on a Path, XXXVI · 18 December 2026

[中文 PDF](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/main/excess/papers/Excess_ZH.pdf) · [English PDF](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/main/excess/papers/Excess_EN.pdf) · [Lean](ExcessMain.lean) · [核验记录](build-log.txt) · [完整证明包](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/raw/refs/heads/main/excess/Excess_Lean4.zip) · [复算](checks/check.py)

固定三条独立免费捷径的概率总和 $s$，允许重新优化所有端点。若 $s\le5/4$，等分唯一地使最优平均距离最大。与等分的差距至少为三个概率两两差值的平方和除以 1800。证明把恰开一条和两条时的距离放在同一个不等式中估计。本文不判定超过单位预算时的最小值。

For three independent free shortcuts, equal allocation uniquely maximizes the optimized distance up to total rate $5/4$. The gap is at least the sum of squared pairwise rate differences divided by 1800. This is a sufficient range. No sharp threshold is claimed.

Lean 4.19.0 · `Excess36.joint` · `Excess36.bound` · `Excess36.equality`

## 复现 · Reproduction

从解压后的 excess 目录执行下列命令。请安装 elan、Git 和 Python 3.10 或更新版本。首次构建需要联网获取 Mathlib 缓存。使用空构建目录可以从源文件重新核验全部模块。复用同一目录可在中断后继续。

Run in the extracted excess directory with elan, Git and Python 3.10 or newer. Lean 4.19.0 and Mathlib v4.19.0 are pinned. Use an empty proof directory for a clean check. Lower the job count if memory is limited.

~~~sh
sha256sum -c SHA256SUMS
python3 -B checks/check.py
lake exe cache get
lake env python3 verify.py --jobs 4 --build-dir .proof
~~~

另附 Typst 源文件。PDF 可在页面顶部单独下载。Rebuild the PDFs using Typst 0.15.2 with Libertinus Serif, Liberation Sans, DejaVu Sans Mono and Noto Serif/Sans CJK SC.

~~~sh
cd papers
typst compile zh.typ Excess_ZH.pdf
typst compile en.typ Excess_EN.pdf
~~~

Zijia Zhang 发起并指导研究。ChatGPT 协助推导、计算、形式化与双语写作。工作稿未经同行评审，不主张优先权。

Zijia Zhang initiated and directed the project. ChatGPT assisted with derivations, calculations, formalization and bilingual drafting. This working manuscript has not been peer reviewed and makes no priority claim.
