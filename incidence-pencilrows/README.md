# 125　两条基线之间的无坐标投影定理

**A coordinate-free projection theorem for two bases**

Zijia Zhang · Stochastic Shortcuts on a Path, CXXV · 19 December 2026

[中文 PDF](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/main/incidence-pencilrows/papers/PencilRows_ZH.pdf) · [English PDF](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/main/incidence-pencilrows/papers/PencilRows_EN.pdf) · [Lean](PencilRowsMain.lean) · [核验记录](build-log.txt) · [完整证明包](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/raw/refs/heads/main/incidence-pencilrows/PencilRows_Lean4.zip) · [复算](checks/check.py)

在三条不共点的基线上，如果两个指定逆像从第三条线上的一点互相投影，换成共同目标后的逆像仍互相投影。只需第三条线上一个指定映射。

On three nonconcurrent bases, suppose two inverse images correspond under projection from a point of the third base. They still correspond after changing to a common target. One prescribed entry on the third base suffices.

Lean 4.19.0 · `Trade.move125`.

## 复现 · Reproduction

从解压后的 incidence-pencilrows 目录执行下列命令。请安装 elan、Git 和 Python 3.10 或更新版本。首次构建需要联网获取 Mathlib 缓存。使用空构建目录可以从源文件重新核验全部模块。复用同一目录可在中断后继续。

Run in the extracted incidence-pencilrows directory with elan, Git and Python 3.10 or newer. Lean 4.19.0 and Mathlib v4.19.0 are pinned. Use an empty proof directory for a clean check. Lower the job count if memory is limited.

~~~sh
sha256sum -c SHA256SUMS
python3 -B checks/check.py
lake exe cache get
lake env python3 verify.py --jobs 4 --build-dir .proof
~~~

另附 Typst 源文件。PDF 可在页面顶部单独下载。Rebuild the PDFs using Typst 0.15.2 with Libertinus Serif, Liberation Sans, DejaVu Sans Mono and Noto Serif/Sans CJK SC.

~~~sh
cd papers
typst compile zh.typ PencilRows_ZH.pdf
typst compile en.typ PencilRows_EN.pdf
~~~

Zijia Zhang 发起并指导研究。ChatGPT 协助推导、计算、形式化与双语写作。工作稿未经同行评审，不主张优先权。

Zijia Zhang initiated and directed the project. ChatGPT assisted with derivations, calculations, formalization and bilingual drafting. This working manuscript has not been peer reviewed and makes no priority claim.
