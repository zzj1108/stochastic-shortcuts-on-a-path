# 33　开通概率接近四分之一时三条随机捷径的最优布局与不可微边界

**Optimal layouts and tie planes for three stochastic shortcuts near one-quarter availability**

Zijia Zhang · Stochastic Shortcuts on a Path, XXXIII · 18 December 2026

[中文稿](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/main/chambers/papers/Chambers_ZH.pdf) · [English paper](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/main/chambers/papers/Chambers_EN.pdf) · [Lean](ChambersMain.lean) · [Build log](build-log.txt) · [Proof archive](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/raw/refs/heads/main/chambers/Chambers_Lean4.zip) · [Exact audit](checks/check.py)

## 全局最优布局 · Global minimizers

在单位线段上放置三条独立开通、双向免费的捷径，最小化两个独立均匀点之间的平均最短距离。三个开通概率允许各自变化。设

$$
K=\{p:\max_i |p_i-1/4|\le 10^{-11}\}.
$$

For each $p\in K$, simultaneously relabel rates and shortcuts so $p_0\le p_2\le p_1$. Among all possible endpoint placements, there is a unique canonical set of sites $0<a<b<c<d<1$ with $b-a<d-c$ supporting the optimal layout

$$
W=((a,c),(a,d),(b,d)).
$$

概率从低到高依次分配给 $ac,bd,ad$。镜像和交换相等概率的标签给出全部最优布局。计数时保留边的编号和路径方向。

| 开通概率 · Rates | 带编号最优解 · Labelled minima | 立方体内部的最优值 · Value in the interior |
| --- | ---: | --- |
| 两两不同 · All distinct | 2 | 可微 · Differentiable |
| 恰有两个相等 · Exactly two equal | 4 | 不可微 · Nondifferentiable |
| 全部相等 · All equal | 12 | 不可微 · Nondifferentiable |

![Six orderings of opening probabilities at mean one quarter, with the optimal four sites and their edge assignments](papers/phases.svg)

For sorted $p,q$ in the cube, the canonical sites move by at most $1800\|p-q\|_\infty$. Keeping the old layout at the new rates costs at most $64800\|p-q\|_\infty^2$ above the minimum. If $p_i=p_j$ for $(i,j)=(0,2)$ or $(2,1)$, then for all $t\ge0$ with both perturbed vectors feasible,

$$
2V(p)-V(p+te_i)-V(p-te_i)\ge t/4000.
$$

上述半径是充分界。第 18 篇在三个概率同时等于四分之一时的分类在这里扩展到三维邻域。第 32 篇研究的较低概率区间仍在本定理的范围之外。This result concerns a small probability cube. It gives no maximality claim for the radius or classification at the lower transition.

## 证明路径 · Proof map

All new declarations are in **LimitPath.Split33**. Begin with [ChambersMain.lean](ChambersMain.lean). The archive includes the transitive source dependencies, including the earlier integral and localization proofs.

| Manuscript | Lean sources | Key statements |
| --- | --- | --- |
| §§1–3 | [Rates33](Rates33.lean), [Sites33](Sites33.lean), [Relabel33](Relabel33.lean), [Local33](Local33.lean) | rate_bound, localize, merge, tight_win, decompose |
| §4 | [Assignment33](Assignment33.lean) | reference, assignment_gaps, assigned |
| §§5–6 | [Cubic33](Cubic33.lean), [Growth33](Growth33.lean), [Count33](Count33.lean), [Class33](Class33.lean) | growth, unique, classify, card, classification |
| §§7–8 | [Value33](Value33.lean), [Wall33](Wall33.lean), [ChambersMain](ChambersMain.lean) | lipschitz (Growth33), envelope, derivative, smooth_iff, corners, chambers, phase_diagram |

## 复现 · Reproduce

解压证明包后进入 chambers 目录。需要 elan、Git、Python 3.10 或更高版本。清空或更换构建目录可从头核验。首次下载 Mathlib 及其缓存需要联网。压缩包包含中英文稿源文件，已生成的 PDF 在上方单独下载。

From the extracted chambers directory on Linux with elan, Git and Python 3.10+, run the commands below. Use a fresh build directory for a clean check. Repeating the last line with the same directory resumes an interrupted build. Reduce the job count if memory is limited.

~~~sh
sha256sum -c SHA256SUMS
python3 -B checks/check.py
lake exe cache get
lake env python3 verify.py --jobs 4 --build-dir .proof
~~~

The pinned versions are Lean 4.19.0 and Mathlib v4.19.0. The supplied build log covers 225 modules. This run built 87 modules, including 12 new ones, and reused 138 unchanged dependencies with their verification records. The 411 axiom reports cover 374 distinct declarations and list only propext, Classical.choice and Quot.sound. The separate Python check uses rational polygon integration to test 128 identities and checks assignments at the reference sites on a 27-point grid. These tests supply no hypotheses to Lean.

使用 Typst 0.15.2 从稿源重建双语 PDF。图形源文件为 [figure.py](papers/figure.py)，已附生成的 SVG。Rebuild the papers with Typst, Libertinus Serif, Liberation Sans, DejaVu Sans Mono and Noto Serif/Sans CJK SC. The included vector diagram requires no regeneration.

~~~sh
cd papers
typst compile zh.typ Chambers_ZH.pdf
typst compile en.typ Chambers_EN.pdf
~~~

Zijia Zhang 发起并指导研究。ChatGPT 协助推导、计算、形式化与双语写作。工作稿未经同行评审，不主张优先权。

Zijia Zhang initiated and directed the research. ChatGPT assisted with derivation, computation, formalization and bilingual writing. The working manuscript has not been peer reviewed and makes no priority claim.
