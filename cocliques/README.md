# 55　57 度摩尔图的独立集上界与近等号结构

**Independent sets and near equality in degree-57 Moore graphs**

Zijia Zhang · Stochastic Shortcuts on a Path, LV · 18 December 2026

[中文 PDF](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/main/cocliques/papers/Coclique_ZH.pdf) · [English PDF](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/main/cocliques/papers/Coclique_EN.pdf) · [Lean](CocliqueMain.lean) · [核验记录](build-log.txt) · [完整证明包](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/raw/refs/heads/main/cocliques/Coclique_Lean4.zip) · [复算](checks/check.py)

假设存在 57 度直径二摩尔图。经典霍夫曼界给出独立数至多 400。本篇分析上界两侧相差一个顶点的情况。

- **399 点**　每个 399 点独立集都能唯一扩充为 400 点独立集。故独立数只能为 400 或至多 398。
- **401 点**　每个 401 点集至少诱导 8 条边。等号成立时八条边共用一个端点，删去该点是得到 400 点独立集的唯一方式。反之，若能删去一点得到独立集，就恰有八条边。

For a hypothetical degree-57 Moore graph, every independent 399-set extends uniquely to an independent 400-set. Every 401-set induces at least eight edges. Equality is equivalent to admitting a single-vertex deletion that leaves an independent set. In that case the deletion is unique and all eight edges meet at the deleted vertex. The arguments do not establish existence of the graph or of any of these configurations.

| 结论 · Result | Lean 4.19.0 |
| --- | --- |
| 经典界与等号 · Ratio bound and equality | `Moore.coclique_bound`, `Moore.coclique400` |
| 排除负偏差 · Sign constraint | `negative_budget`, `Moore.no_negatives` |
| 唯一扩充 · Completion | `Moore.unique_extension399` |
| 星形与唯一删除 · Star and deletion | `Moore.star401`, `Moore.supersaturation401` |

代码中每条内部边按两个方向计数。独立程序以矩条件枚举了 3,225 个 399 点情形的外部频数向量，并检查 401 点情形至多八条边时的约束。

Lean counts both orientations of each internal edge. Independent checks enumerate 3,225 outside frequency vectors for size 399 and test the arithmetic for size 401 with at most eight induced edges.

## 复现 · Reproduction

从解压后的 cocliques 目录执行下列命令。请安装 elan、Git 和 Python 3.10 或更新版本。首次构建需要联网获取 Mathlib 缓存。使用空构建目录可以从源文件重新核验全部模块。复用同一目录可在中断后继续。

Run in the extracted cocliques directory with elan, Git and Python 3.10 or newer. Lean 4.19.0 and Mathlib v4.19.0 are pinned. Use an empty proof directory for a clean check. Lower the job count if memory is limited.

~~~sh
sha256sum -c SHA256SUMS
python3 -B checks/check.py
lake exe cache get
lake env python3 verify.py --jobs 4 --build-dir .proof
~~~

另附 Typst 源文件。PDF 可在页面顶部单独下载。Rebuild the PDFs using Typst 0.15.2 with Libertinus Serif, Liberation Sans, DejaVu Sans Mono and Noto Serif/Sans CJK SC.

~~~sh
cd papers
typst compile zh.typ Coclique_ZH.pdf
typst compile en.typ Coclique_EN.pdf
~~~

Zijia Zhang 发起并指导研究。ChatGPT 协助推导、计算、形式化与双语写作。工作稿未经同行评审，不主张优先权。

Zijia Zhang initiated and directed the project. ChatGPT assisted with derivations, calculations, formalization and bilingual drafting. This working manuscript has not been peer reviewed and makes no priority claim.
