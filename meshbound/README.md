# 41　有限路径的预算集中与百点充分界

**A hundred-vertex bound for budget concentration on paths**

Zijia Zhang · Stochastic Shortcuts on a Path, XLI · 18 December 2026

[中文 PDF](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/main/meshbound/papers/Mesh_ZH.pdf) · [English PDF](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/main/meshbound/papers/Mesh_EN.pdf) · [Lean](MeshMain.lean) · [核验记录](build-log.txt) · [完整证明包](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/raw/refs/heads/main/meshbound/Mesh_Lean4.zip) · [复算](checks/check.py)

将第 40 篇的充分规模由 1000 降至 100，保留任意可行边数和原有的概率分散惩罚。100 点算例按 0 起编号，唯一最优单边是 (20,79)。

For a path on at least 100 vertices and a total independent activation budget at most one, the full positive budget belongs on one optimal chord. The quantitative penalty from Paper 40 survives unchanged.

Lean 4.19.0 · `Mesh41.best` · `Mesh41.triple` · `Mesh41.finite_budget`

## 复现 · Reproduction

从解压后的 meshbound 目录执行下列命令。请安装 elan、Git 和 Python 3.10 或更新版本。首次构建需要联网获取 Mathlib 缓存。使用空构建目录可以从源文件重新核验全部模块。复用同一目录可在中断后继续。

Run in the extracted meshbound directory with elan, Git and Python 3.10 or newer. Lean 4.19.0 and Mathlib v4.19.0 are pinned. Use an empty proof directory for a clean check. Lower the job count if memory is limited.

~~~sh
sha256sum -c SHA256SUMS
python3 -B checks/check.py
lake exe cache get
lake env python3 verify.py --jobs 4 --build-dir .proof
~~~

另附 Typst 源文件。PDF 可在页面顶部单独下载。Rebuild the PDFs using Typst 0.15.2 with Libertinus Serif, Liberation Sans, DejaVu Sans Mono and Noto Serif/Sans CJK SC.

~~~sh
cd papers
typst compile zh.typ Mesh_ZH.pdf
typst compile en.typ Mesh_EN.pdf
~~~

Zijia Zhang 发起并指导研究。ChatGPT 协助推导、计算、形式化与双语写作。工作稿未经同行评审，不主张优先权。

Zijia Zhang initiated and directed the project. ChatGPT assisted with derivations, calculations, formalization and bilingual drafting. This working manuscript has not been peer reviewed and makes no priority claim.
