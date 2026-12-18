# 103　删点模式的七元等价类

**Seven-point classes of identical deletions**

Zijia Zhang · Stochastic Shortcuts on a Path, CIII · 18 December 2026

[中文 PDF](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/main/saturation-classes/papers/Classes_ZH.pdf) · [English PDF](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/main/saturation-classes/papers/Classes_EN.pdf) · [Lean](ClassesMain.lean) · [核验记录](build-log.txt) · [完整证明包](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/raw/refs/heads/main/saturation-classes/Classes_Lean4.zip) · [复算](checks/check.py)

除共同删点外，中心集的其余 399 点按删点模式分成 57 个七元类。每点恰被八个成员删去。

The 399 remaining center points split into 57 classes of seven by deletion pattern. Each point is omitted by exactly eight members.

Lean 4.19.0 · `Trade.size103`, `Trade.class103`, `Trade.del103`, `Trade.freq103`.

## 复现 · Reproduction

从解压后的 saturation-classes 目录执行下列命令。请安装 elan、Git 和 Python 3.10 或更新版本。首次构建需要联网获取 Mathlib 缓存。使用空构建目录可以从源文件重新核验全部模块。复用同一目录可在中断后继续。

Run in the extracted saturation-classes directory with elan, Git and Python 3.10 or newer. Lean 4.19.0 and Mathlib v4.19.0 are pinned. Use an empty proof directory for a clean check. Lower the job count if memory is limited.

~~~sh
sha256sum -c SHA256SUMS
python3 -B checks/check.py
lake exe cache get
lake env python3 verify.py --jobs 4 --build-dir .proof
~~~

另附 Typst 源文件。PDF 可在页面顶部单独下载。Rebuild the PDFs using Typst 0.15.2 with Libertinus Serif, Liberation Sans, DejaVu Sans Mono and Noto Serif/Sans CJK SC.

~~~sh
cd papers
typst compile zh.typ Classes_ZH.pdf
typst compile en.typ Classes_EN.pdf
~~~

Zijia Zhang 发起并指导研究。ChatGPT 协助推导、计算、形式化与双语写作。工作稿未经同行评审，不主张优先权。

Zijia Zhang initiated and directed the project. ChatGPT assisted with derivations, calculations, formalization and bilingual drafting. This working manuscript has not been peer reviewed and makes no priority claim.
