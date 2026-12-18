# 92　四步路径的公共邻点与七点交集

**A common neighbor and a seven-point intersection**

Zijia Zhang · Stochastic Shortcuts on a Path, XCII · 18 December 2026

[中文 PDF](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/main/exchange-fan/papers/Fan_ZH.pdf) · [English PDF](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/main/exchange-fan/papers/Fan_EN.pdf) · [Lean](FanMain.lean) · [核验记录](build-log.txt) · [完整证明包](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/raw/refs/heads/main/exchange-fan/Fan_Lean4.zip) · [复算](checks/check.py)

在假设的 57 度摩尔图中，四步紧交换的两个回归点有一个可以从中间三项直接确定的公共邻点。首步新增与末步删除恰重合七点。

In a hypothetical degree-57 Moore graph the two returning points of four tight steps have a common neighbor determined by the middle three sets. Exactly seven first-step additions are deleted at the final step.

母图公共邻点由中间三项确定。末步向首步新增集合补入零点，删去七点。

Lean 4.19.0 · `Trade.Four.link92`, `Trade.Four.seven92`. The check tests 2520 smaller walks with an alternating point.

## 复现 · Reproduction

从解压后的 exchange-fan 目录执行下列命令。请安装 elan、Git 和 Python 3.10 或更新版本。首次构建需要联网获取 Mathlib 缓存。使用空构建目录可以从源文件重新核验全部模块。复用同一目录可在中断后继续。

Run in the extracted exchange-fan directory with elan, Git and Python 3.10 or newer. Lean 4.19.0 and Mathlib v4.19.0 are pinned. Use an empty proof directory for a clean check. Lower the job count if memory is limited.

~~~sh
sha256sum -c SHA256SUMS
python3 -B checks/check.py
lake exe cache get
lake env python3 verify.py --jobs 4 --build-dir .proof
~~~

另附 Typst 源文件。PDF 可在页面顶部单独下载。Rebuild the PDFs using Typst 0.15.2 with Libertinus Serif, Liberation Sans, DejaVu Sans Mono and Noto Serif/Sans CJK SC.

~~~sh
cd papers
typst compile zh.typ Fan_ZH.pdf
typst compile en.typ Fan_EN.pdf
~~~

Zijia Zhang 发起并指导研究。ChatGPT 协助推导、计算、形式化与双语写作。工作稿未经同行评审，不主张优先权。

Zijia Zhang initiated and directed the project. ChatGPT assisted with derivations, calculations, formalization and bilingual drafting. This working manuscript has not been peer reviewed and makes no priority claim.
