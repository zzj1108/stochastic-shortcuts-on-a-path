# 93　四步路径两端在中心之外的三个公共点

**Three shared exterior points at the ends of a four-step path**

Zijia Zhang · Stochastic Shortcuts on a Path, XCIII · 18 December 2026

[中文 PDF](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/main/exchange-witness/papers/Witness_ZH.pdf) · [English PDF](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/main/exchange-witness/papers/Witness_EN.pdf) · [Lean](WitnessMain.lean) · [核验记录](build-log.txt) · [完整证明包](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/raw/refs/heads/main/exchange-witness/Witness_Lean4.zip) · [复算](checks/check.py)

假设存在 57 度摩尔图。在四步不立即折返的紧交换中，两端独立集共有 220 点，其中恰有三点位于中心独立集外。由此确定两端相对中心共同删除了 27 点。

For four tight exchanges without immediate reversal in a hypothetical degree-57 Moore graph, exactly three of the 220 points common to the endpoints lie outside the central set. The two ends delete 27 common points relative to the center.

两端与中心的三重交集大小为 217，外部交数为 3，两端共同删除 27 点。

Lean 4.19.0 · `Trade.Four.outside93`, `Trade.Four.core93`. The remaining cells follow by subtraction.

## 复现 · Reproduction

从解压后的 exchange-witness 目录执行下列命令。请安装 elan、Git 和 Python 3.10 或更新版本。首次构建需要联网获取 Mathlib 缓存。使用空构建目录可以从源文件重新核验全部模块。复用同一目录可在中断后继续。

Run in the extracted exchange-witness directory with elan, Git and Python 3.10 or newer. Lean 4.19.0 and Mathlib v4.19.0 are pinned. Use an empty proof directory for a clean check. Lower the job count if memory is limited.

~~~sh
sha256sum -c SHA256SUMS
python3 -B checks/check.py
lake exe cache get
lake env python3 verify.py --jobs 4 --build-dir .proof
~~~

另附 Typst 源文件。PDF 可在页面顶部单独下载。Rebuild the PDFs using Typst 0.15.2 with Libertinus Serif, Liberation Sans, DejaVu Sans Mono and Noto Serif/Sans CJK SC.

~~~sh
cd papers
typst compile zh.typ Witness_ZH.pdf
typst compile en.typ Witness_EN.pdf
~~~

Zijia Zhang 发起并指导研究。ChatGPT 协助推导、计算、形式化与双语写作。工作稿未经同行评审，不主张优先权。

Zijia Zhang initiated and directed the project. ChatGPT assisted with derivations, calculations, formalization and bilingual drafting. This working manuscript has not been peer reviewed and makes no priority claim.
