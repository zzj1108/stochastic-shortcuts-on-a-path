# 63　57 度摩尔图中九个活跃分支的排除

**Excluding nine active branches in degree-57 Moore graphs**

Zijia Zhang · Stochastic Shortcuts on a Path, LXIII · 18 December 2026

[中文 PDF](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/main/ninesupport/papers/Saturation_ZH.pdf) · [English PDF](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/main/ninesupport/papers/Saturation_EN.pdf) · [Lean](SaturationMain.lean) · [核验记录](build-log.txt) · [完整证明包](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/raw/refs/heads/main/ninesupport/Saturation_Lean4.zip) · [复算](checks/check.py)

假设存在 57 度直径二摩尔图，固定任意根，将第二层每个分支等分为 $b$ 块，其中 $1<b<56$。若两支之间的匹配未能保持分块，称这一对失配。我们证明，至少有十个分支参与失配。失配的无序对至少有 25 对，$b\ge4$ 时至少有 29 对。若 $b=4$ 且有不活跃分支，则至少有 30 对。

For any rooted equal-block refinement of a hypothetical degree-57 diameter-two Moore graph, at least ten branches participate in failed matchings. If exactly nine did, the columns of $K=(A-7I)D$ would reverse sign along every edge between the active branches. Comparing two row sums would then force symmetry, contradicting $K^{\mathsf T}-K=15D\ne0$. The average inequality from Paper 61 gives at least 25 failed pairs, at least 29 for $b\ge4$, and at least 30 for $b=4$ with an inactive branch.

| 证明内容 · Result | Lean 4.19.0 · `Shortcuts.Horizon` |
| --- | --- |
| 邻点和与变号 · Neighbor sums and reversal | `Moore.partner_sum`, `Moore.sign_reversal` |
| 矩阵恒等式 · Matrix identities | `Split.K_transpose`, `Split.K_left`, `Split.K_right` |
| 异支对称与十支下界 · Symmetry and support | `Split.K_cross`, `Split.ten` |
| 失配对数与根处分块 · Pair bounds and rooted splits | `Split.more_pairs`, `Split.ten_rooted` |

Lean 已检验主定理及上述失配对数的下界。分量内正负点数的推论属于正文证明。独立程序遍历霍夫曼–辛格尔顿图的 1,750 个根与四支组合，检验变号向量及局部矩阵恒等式。57 度检验只枚举数值约束。本文没有判定图的存在性或下界能否达到。

Lean verifies the main theorem and the stated pair bounds. The sign counts within a component are a written corollary. The independent checker tests sign vectors and local matrix identities on all 1,750 choices of a root and four branches in the Hoffman–Singleton graph. Only numerical constraints are enumerated in degree 57. Existence and attainment remain outside the result.

## 复现 · Reproduction

从解压后的 ninesupport 目录执行下列命令。请安装 elan、Git 和 Python 3.10 或更新版本。首次构建需要联网获取 Mathlib 缓存。使用空构建目录可以从源文件重新核验全部模块。复用同一目录可在中断后继续。

Run in the extracted ninesupport directory with elan, Git and Python 3.10 or newer. Lean 4.19.0 and Mathlib v4.19.0 are pinned. Use an empty proof directory for a clean check. Lower the job count if memory is limited.

~~~sh
sha256sum -c SHA256SUMS
python3 -B checks/check.py
lake exe cache get
lake env python3 verify.py --jobs 4 --build-dir .proof
~~~

另附 Typst 源文件。PDF 可在页面顶部单独下载。Rebuild the PDFs using Typst 0.15.2 with Libertinus Serif, Liberation Sans, DejaVu Sans Mono and Noto Serif/Sans CJK SC.

~~~sh
cd papers
typst compile zh.typ Saturation_ZH.pdf
typst compile en.typ Saturation_EN.pdf
~~~

Zijia Zhang 发起并指导研究。ChatGPT 协助推导、计算、形式化与双语写作。工作稿未经同行评审，不主张优先权。

Zijia Zhang initiated and directed the project. ChatGPT assisted with derivations, calculations, formalization and bilingual drafting. This working manuscript has not been peer reviewed and makes no priority claim.
