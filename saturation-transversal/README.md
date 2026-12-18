# 105　每条直线上的横截设计

**A transversal design over every line**

Zijia Zhang · Stochastic Shortcuts on a Path, CV · 18 December 2026

[中文 PDF](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/main/saturation-transversal/papers/Transversal_ZH.pdf) · [English PDF](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/main/saturation-transversal/papers/Transversal_EN.pdf) · [Lean](TransversalMain.lean) · [核验记录](build-log.txt) · [完整证明包](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/raw/refs/heads/main/saturation-transversal/Transversal_Lean4.zip) · [复算](checks/check.py)

每条直线对应一个横截设计。八个七元类是组，49 个外部顶点的中心邻域是区组，每对异组点恰同现一次。

Each line supports a transversal design. Eight groups of seven meet 49 blocks given by exterior neighborhoods in the center. Every cross-group pair occurs once.

Lean 4.19.0 · `Trade.hit105`, `Trade.pair105`.

## 复现 · Reproduction

从解压后的 saturation-transversal 目录执行下列命令。请安装 elan、Git 和 Python 3.10 或更新版本。首次构建需要联网获取 Mathlib 缓存。使用空构建目录可以从源文件重新核验全部模块。复用同一目录可在中断后继续。

Run in the extracted saturation-transversal directory with elan, Git and Python 3.10 or newer. Lean 4.19.0 and Mathlib v4.19.0 are pinned. Use an empty proof directory for a clean check. Lower the job count if memory is limited.

~~~sh
sha256sum -c SHA256SUMS
python3 -B checks/check.py
lake exe cache get
lake env python3 verify.py --jobs 4 --build-dir .proof
~~~

另附 Typst 源文件。PDF 可在页面顶部单独下载。Rebuild the PDFs using Typst 0.15.2 with Libertinus Serif, Liberation Sans, DejaVu Sans Mono and Noto Serif/Sans CJK SC.

~~~sh
cd papers
typst compile zh.typ Transversal_ZH.pdf
typst compile en.typ Transversal_EN.pdf
~~~

Zijia Zhang 发起并指导研究。ChatGPT 协助推导、计算、形式化与双语写作。工作稿未经同行评审，不主张优先权。

Zijia Zhang initiated and directed the project. ChatGPT assisted with derivations, calculations, formalization and bilingual drafting. This working manuscript has not been peer reviewed and makes no priority claim.
