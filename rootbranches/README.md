# 51　摩尔图的根分支与分支间的完美匹配

**Root branches and perfect matchings in Moore graphs**

Zijia Zhang · Stochastic Shortcuts on a Path, LI · 18 December 2026

[中文 PDF](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/main/rootbranches/papers/Branches_ZH.pdf) · [English PDF](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/main/rootbranches/papers/Branches_EN.pdf) · [Lean](BranchesMain.lean) · [核验记录](build-log.txt) · [完整证明包](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/raw/refs/heads/main/rootbranches/Branches_Lean4.zip) · [复算](checks/check.py)

固定直径二摩尔图的任意根，第二层分成 $k$ 个大小为 $k-1$ 的独立集。任意两支之间的邻接关系是完美匹配。把直接匹配和经第三分支的匹配复合统一编号，每对有序异分支就给出一个 $k-1$ 阶拉丁方。若 57 度摩尔图存在，每个根有 57 支，每支 56 个顶点。

For any root in a diameter-two Moore graph, the second layer splits into independent branches joined pairwise by perfect matchings. A direct matching and the compositions through all third branches give a Latin square of order $k-1$ for each ordered pair of distinct branches. The degree-57 result is conditional. This paper formalizes a known representation and derives the route table from the local graph conditions.

| 证明内容 · Result | Lean 4.19.0 |
| --- | --- |
| 分支划分 · Partition | `Moore.branch_card`, `Moore.branch_partition`, `Moore.branch_free` |
| 完美匹配 · Perfect matchings | `Moore.mate`, `Moore.branch_equiv` |
| 路线拉丁方 · Latin squares | `Moore.branch_route`, `Moore.route_endpoint`, `Moore.route_source`, `Moore.route_latin` |
| 57 度条件推论 · Conditional specialization | `Moore.root57` |

独立复算遍历五边形、彼得森图和霍夫曼–辛格尔顿图的全部根与有序异分支对，覆盖 2,170 张表和 75,850 格。

Independent checks cover all roots and ordered distinct branch pairs on the pentagon, Petersen graph and Hoffman–Singleton graph, totaling 2,170 tables and 75,850 cells.

## 复现 · Reproduction

从解压后的 rootbranches 目录执行下列命令。请安装 elan、Git 和 Python 3.10 或更新版本。首次构建需要联网获取 Mathlib 缓存。使用空构建目录可以从源文件重新核验全部模块。复用同一目录可在中断后继续。

Run in the extracted rootbranches directory with elan, Git and Python 3.10 or newer. Lean 4.19.0 and Mathlib v4.19.0 are pinned. Use an empty proof directory for a clean check. Lower the job count if memory is limited.

~~~sh
sha256sum -c SHA256SUMS
python3 -B checks/check.py
lake exe cache get
lake env python3 verify.py --jobs 4 --build-dir .proof
~~~

另附 Typst 源文件。PDF 可在页面顶部单独下载。Rebuild the PDFs using Typst 0.15.2 with Libertinus Serif, Liberation Sans, DejaVu Sans Mono and Noto Serif/Sans CJK SC.

~~~sh
cd papers
typst compile zh.typ Branches_ZH.pdf
typst compile en.typ Branches_EN.pdf
~~~

Zijia Zhang 发起并指导研究。ChatGPT 协助推导、计算、形式化与双语写作。工作稿未经同行评审，不主张优先权。

Zijia Zhang initiated and directed the project. ChatGPT assisted with derivations, calculations, formalization and bilingual drafting. This working manuscript has not been peer reviewed and makes no priority claim.
