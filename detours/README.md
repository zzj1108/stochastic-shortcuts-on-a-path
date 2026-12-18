# 46　摩尔图的短绕路与多边故障距离上界

**Short detours and simultaneous edge failures in Moore graphs**

Zijia Zhang · Stochastic Shortcuts on a Path, XLVI · 18 December 2026

[中文 PDF](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/main/detours/papers/Detours_ZH.pdf) · [English PDF](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/main/detours/papers/Detours_EN.pdf) · [Lean](DetoursMain.lean) · [核验记录](build-log.txt) · [完整证明包](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/raw/refs/heads/main/detours/Detours_Lean4.zip) · [复算](checks/check.py)

给定度数 k 的直径二摩尔图，任意少于 k 条边失效时，原非邻点最多相距三步，每条失效边的两端恰相距四步。因此任何非空的这类失效都使直径恰为四。

After any nonempty set of fewer than k edge failures in a diameter-two Moore graph of degree k, the diameter is exactly four. The proof assigns at most one first-neighbor choice to each failed edge.

Lean 4.19.0 · `Moore.three` · `Moore.four` · `Moore.diameter`

## 复现 · Reproduction

从解压后的 detours 目录执行下列命令。请安装 elan、Git 和 Python 3.10 或更新版本。首次构建需要联网获取 Mathlib 缓存。使用空构建目录可以从源文件重新核验全部模块。复用同一目录可在中断后继续。

Run in the extracted detours directory with elan, Git and Python 3.10 or newer. Lean 4.19.0 and Mathlib v4.19.0 are pinned. Use an empty proof directory for a clean check. Lower the job count if memory is limited.

~~~sh
sha256sum -c SHA256SUMS
python3 -B checks/check.py
lake exe cache get
lake env python3 verify.py --jobs 4 --build-dir .proof
~~~

另附 Typst 源文件。PDF 可在页面顶部单独下载。Rebuild the PDFs using Typst 0.15.2 with Libertinus Serif, Liberation Sans, DejaVu Sans Mono and Noto Serif/Sans CJK SC.

~~~sh
cd papers
typst compile zh.typ Detours_ZH.pdf
typst compile en.typ Detours_EN.pdf
~~~

Zijia Zhang 发起并指导研究。ChatGPT 协助推导、计算、形式化与双语写作。工作稿未经同行评审，不主张优先权。

Zijia Zhang initiated and directed the project. ChatGPT assisted with derivations, calculations, formalization and bilingual drafting. This working manuscript has not been peer reviewed and makes no priority claim.
