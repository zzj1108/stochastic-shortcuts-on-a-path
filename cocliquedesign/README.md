# 56　57 度摩尔图的极值独立集与 343 点交集条件

**Extremal cocliques and the 343-point intersection condition in degree-57 Moore graphs**

Zijia Zhang · Stochastic Shortcuts on a Path, LVI · 18 December 2026

[中文 PDF](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/main/cocliquedesign/papers/Design_ZH.pdf) · [English PDF](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/main/cocliquedesign/papers/Design_EN.pdf) · [Lean](DesignMain.lean) · [核验记录](build-log.txt) · [完整证明包](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/raw/refs/heads/main/cocliquedesign/Design_Lean4.zip) · [复算](checks/check.py)

设 57 度直径二摩尔图含有两个不同的 400 点独立集。我们证明它们至多共享 **343 个点**。固定其中一个独立集 $S$，为每个外部顶点 $x$ 取区组 $B_x=N(x)\cap S$ 和平行类标号集 $F_x=\{x\}\cup(N(x)\setminus S)$。

给定 57 个外部顶点组成的集合 $C$，它们可以替换 $S$ 中的 57 个点并保持独立性，当且仅当相应的 $F_x$ 两两不交且相应的 $B_x$ 没有公共点。换出的 57 个点和这些区组构成七阶射影平面的关联结构。结论以图和 400 点独立集存在为前提，未证明存在性或交集上界可达。

Two distinct 400-vertex cocliques in a degree-57 diameter-two Moore graph meet in at most **343 vertices**. A prescribed set of 57 outside vertices realizes equality by exchange exactly when the associated parallel classes are pairwise disjoint and their center blocks have no common point. The replaced points and selected blocks form a projective plane of order seven. Neither the hypothesized configuration nor attainment of the bound is asserted.

| 结果 · Result | Lean 4.19.0 · Shortcuts.Horizon.Design |
| --- | --- |
| 设计与平行类 · Design and parallel classes | `design`, `parallel`, `pencil` |
| 交集上界 · Overlap bound | `overlap_bound` |
| 等号与交换 · Exchange criterion | `exchange_iff` |
| 射影平面关联 · Plane incidences | `tight`, `footprint_size`, `plane` |

另行穷举彼得森图的 5 个四点独立集与霍夫曼–辛格尔顿图的 100 个十五点独立集，核对各自的平行类与交换结果。第 2 节关于其他交集大小的筛选是书面推论。

Independent checks enumerate all five size-four cocliques in the Petersen graph and all 100 size-fifteen cocliques in the Hoffman–Singleton graph. The screening test for other overlaps in Section 2 is a written corollary.


## 复现 · Reproduction

从解压后的 cocliquedesign 目录执行下列命令。请安装 elan、Git 和 Python 3.10 或更新版本。首次构建需要联网获取 Mathlib 缓存。使用空构建目录可以从源文件重新核验全部模块。复用同一目录可在中断后继续。

Run in the extracted cocliquedesign directory with elan, Git and Python 3.10 or newer. Lean 4.19.0 and Mathlib v4.19.0 are pinned. Use an empty proof directory for a clean check. Lower the job count if memory is limited.

~~~sh
sha256sum -c SHA256SUMS
python3 -B checks/check.py
lake exe cache get
lake env python3 verify.py --jobs 4 --build-dir .proof
~~~

另附 Typst 源文件。PDF 可在页面顶部单独下载。Rebuild the PDFs using Typst 0.15.2 with Libertinus Serif, Liberation Sans, DejaVu Sans Mono and Noto Serif/Sans CJK SC.

~~~sh
cd papers
typst compile zh.typ Design_ZH.pdf
typst compile en.typ Design_EN.pdf
~~~

Zijia Zhang 发起并指导研究。ChatGPT 协助推导、计算、形式化与双语写作。工作稿未经同行评审，不主张优先权。

Zijia Zhang initiated and directed the project. ChatGPT assisted with derivations, calculations, formalization and bilingual drafting. This working manuscript has not been peer reviewed and makes no priority claim.
