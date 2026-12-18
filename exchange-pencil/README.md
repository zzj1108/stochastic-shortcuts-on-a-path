# 94　中间三项固定时的七点分组

**Seven-point groups over a fixed middle triple**

Zijia Zhang · Stochastic Shortcuts on a Path, XCIV · 18 December 2026

[中文 PDF](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/main/exchange-pencil/papers/Pencil_ZH.pdf) · [English PDF](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/main/exchange-pencil/papers/Pencil_EN.pdf) · [Lean](PencilMain.lean) · [核验记录](build-log.txt) · [完整证明包](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/raw/refs/heads/main/exchange-pencil/Pencil_Lean4.zip) · [复算](checks/check.py)

固定四步紧交换的中间三项，左右端点的选择在同一组 49 个母图顶点上产生两族七点集。同侧不同集合互不相交，异侧任意两集恰交于一点。

Fix the middle triple of a four-step tight walk. Choices of the two ends give two families of seven-sets on the same 49 ambient vertices. Different choices on one side are disjoint, and every pair from opposite sides meets once.

固定中间三项后，49 个外点承载两族七点集。若两侧均有七个选择，则交点给出一一对应。

Lean 4.19.0 · `Trade.Four.group94_size`, `Trade.Four.meet94`, `Trade.Four.disjoint94`.

## 复现 · Reproduction

从解压后的 exchange-pencil 目录执行下列命令。请安装 elan、Git 和 Python 3.10 或更新版本。首次构建需要联网获取 Mathlib 缓存。使用空构建目录可以从源文件重新核验全部模块。复用同一目录可在中断后继续。

Run in the extracted exchange-pencil directory with elan, Git and Python 3.10 or newer. Lean 4.19.0 and Mathlib v4.19.0 are pinned. Use an empty proof directory for a clean check. Lower the job count if memory is limited.

~~~sh
sha256sum -c SHA256SUMS
python3 -B checks/check.py
lake exe cache get
lake env python3 verify.py --jobs 4 --build-dir .proof
~~~

另附 Typst 源文件。PDF 可在页面顶部单独下载。Rebuild the PDFs using Typst 0.15.2 with Libertinus Serif, Liberation Sans, DejaVu Sans Mono and Noto Serif/Sans CJK SC.

~~~sh
cd papers
typst compile zh.typ Pencil_ZH.pdf
typst compile en.typ Pencil_EN.pdf
~~~

Zijia Zhang 发起并指导研究。ChatGPT 协助推导、计算、形式化与双语写作。工作稿未经同行评审，不主张优先权。

Zijia Zhang initiated and directed the project. ChatGPT assisted with derivations, calculations, formalization and bilingual drafting. This working manuscript has not been peer reviewed and makes no priority claim.
