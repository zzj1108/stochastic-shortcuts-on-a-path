# 54　摩尔图任意点集的邻接矩与割边界

**Neighborhood moments and cuts in Moore graphs**

Zijia Zhang · Stochastic Shortcuts on a Path, LIV · 18 December 2026

[中文 PDF](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/main/subsetmoments/papers/Moments_ZH.pdf) · [English PDF](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/main/subsetmoments/papers/Moments_EN.pdf) · [Lean](MomentsMain.lean) · [核验记录](build-log.txt) · [完整证明包](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/raw/refs/heads/main/subsetmoments/Moments_Lean4.zip) · [复算](checks/check.py)

对于任意点集 $S$ 和 57 度直径二摩尔图，令 $s=|S|$，$D=s(3250-s)$，$r=s\bmod 50$，$t=s\bmod 65$。跨越该割的边数 $c$ 满足

$$
\frac{3D+10t(65-t)}{195}\le c\le\frac{3D-13r(50-r)}{150}.
$$

两侧的等号都由每个顶点在 $S$ 内的邻点数刻画。例如，401 个顶点至少诱导 7 条边。所有 57 度结论均以该图存在为前提。

The first two neighborhood moments give a pair of exact squared-residual identities. Integrality improves both cut inequalities, with equality determined by the two nearest integer values. On 401 vertices the induced subgraph must have at least seven edges. These are necessary conditions for a hypothetical degree-57 graph.

| 结论 · Result | Lean 4.19.0 |
| --- | --- |
| 局部恒等式与邻接矩 · Local relation and moments | `Moore.hits_row`, `Moore.hits_first`, `Moore.hits_second` |
| 割与平方和 · Cuts and squares | `Moore.cut57_squares`, `Moore.cut57` |
| 整数修正与等号 · Lattice correction and equality | `residue_moment`, `Moore.rounded_cut57` |

复算涵盖五边形和彼得森图的所有点集、霍夫曼–辛格尔顿图的 510 个样本及 57 度情况下所有点集大小的算术检查。

Independent checks cover all subsets of the pentagon and Petersen graph, 510 samples on the Hoffman–Singleton graph and the arithmetic of all 3,251 subset sizes at degree 57.

## 复现 · Reproduction

从解压后的 subsetmoments 目录执行下列命令。请安装 elan、Git 和 Python 3.10 或更新版本。首次构建需要联网获取 Mathlib 缓存。使用空构建目录可以从源文件重新核验全部模块。复用同一目录可在中断后继续。

Run in the extracted subsetmoments directory with elan, Git and Python 3.10 or newer. Lean 4.19.0 and Mathlib v4.19.0 are pinned. Use an empty proof directory for a clean check. Lower the job count if memory is limited.

~~~sh
sha256sum -c SHA256SUMS
python3 -B checks/check.py
lake exe cache get
lake env python3 verify.py --jobs 4 --build-dir .proof
~~~

另附 Typst 源文件。PDF 可在页面顶部单独下载。Rebuild the PDFs using Typst 0.15.2 with Libertinus Serif, Liberation Sans, DejaVu Sans Mono and Noto Serif/Sans CJK SC.

~~~sh
cd papers
typst compile zh.typ Moments_ZH.pdf
typst compile en.typ Moments_EN.pdf
~~~

Zijia Zhang 发起并指导研究。ChatGPT 协助推导、计算、形式化与双语写作。工作稿未经同行评审，不主张优先权。

Zijia Zhang initiated and directed the project. ChatGPT assisted with derivations, calculations, formalization and bilingual drafting. This working manuscript has not been peer reviewed and makes no priority claim.
