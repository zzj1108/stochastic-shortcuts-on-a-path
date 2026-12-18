# 72　失配邻域的端点度数约束

**Endpoint constraints in mismatch neighborhoods**

Zijia Zhang · Stochastic Shortcuts on a Path, LXXII · 18 December 2026

[中文 PDF](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/main/localpressure/papers/Pressure_ZH.pdf) · [English PDF](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/main/localpressure/papers/Pressure_EN.pdf) · [Lean](PressureMain.lean) · [核验记录](build-log.txt) · [完整证明包](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/raw/refs/heads/main/localpressure/Pressure_Lean4.zip) · [复算](checks/check.py)

在假设存在的 57 度摩尔图中，任意根的第二层分支作非平凡等分块，至少有 34 对失配。若每支至少分成四块，下界提高到 36。

In a hypothetical degree-57 Moore graph, every proper nontrivial equal partition of the branches at any root has at least 34 failed pairs. With at least four blocks per branch the bound rises to 36.

最小正度为 m，非孤立点数为 s。若 (s−3)m 小于 54，则全部高于最小度的点覆盖所有失配边。整数筛选未证明等号可达。

Lean 4.19.0 · `Split.cover72`, `Split.minimum72`, `Split.bound72`. The independent script enumerates necessary parameter inequalities only.

## 复现 · Reproduction

从解压后的 localpressure 目录执行下列命令。请安装 elan、Git 和 Python 3.10 或更新版本。首次构建需要联网获取 Mathlib 缓存。使用空构建目录可以从源文件重新核验全部模块。复用同一目录可在中断后继续。

Run in the extracted localpressure directory with elan, Git and Python 3.10 or newer. Lean 4.19.0 and Mathlib v4.19.0 are pinned. Use an empty proof directory for a clean check. Lower the job count if memory is limited.

~~~sh
sha256sum -c SHA256SUMS
python3 -B checks/check.py
lake exe cache get
lake env python3 verify.py --jobs 4 --build-dir .proof
~~~

另附 Typst 源文件。PDF 可在页面顶部单独下载。Rebuild the PDFs using Typst 0.15.2 with Libertinus Serif, Liberation Sans, DejaVu Sans Mono and Noto Serif/Sans CJK SC.

~~~sh
cd papers
typst compile zh.typ Pressure_ZH.pdf
typst compile en.typ Pressure_EN.pdf
~~~

Zijia Zhang 发起并指导研究。ChatGPT 协助推导、计算、形式化与双语写作。工作稿未经同行评审，不主张优先权。

Zijia Zhang initiated and directed the project. ChatGPT assisted with derivations, calculations, formalization and bilingual drafting. This working manuscript has not been peer reviewed and makes no priority claim.
