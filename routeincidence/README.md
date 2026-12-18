# 62　分支路线表中的平衡回路与分块缺额

**Balanced circuits and block deficits in branch route tables**

Zijia Zhang · Stochastic Shortcuts on a Path, LXII · 18 December 2026

[中文 PDF](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/main/routeincidence/papers/Route_ZH.pdf) · [English PDF](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/main/routeincidence/papers/Route_EN.pdf) · [Lean](RouteMain.lean) · [核验记录](build-log.txt) · [完整证明包](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/raw/refs/heads/main/routeincidence/Route_Lean4.zip) · [复算](checks/check.py)

在假设存在的 57 度直径二摩尔图中，固定任意根和第二层各分支的非平凡等分块。若直接匹配把某一块送入 $t$ 个目标块，至少有 $t-1$ 个第三分支与起点支或终点支之间的匹配也失效。对源块中每个点，直接路线和经过这些第三分支的路线合起来都能到达全部 $t$ 个目标块。

For two rows of the route Latin square, grouping their symbols by target block gives a balanced digraph. Each directly separated pair in a common source block has a nonempty return walk using only third branches incident with another failed matching at one endpoint. For blocks of size two, the number of partial routes between fixed blocks is 0, 2 or 4. The degree-57 conclusions are conditional.

| 证明内容 · Result | Lean 4.19.0 |
| --- | --- |
| 两侧缺额与部分命中 · Deficits and partial hits | `Route.residual`, `Route.residual_target`, `Route.partial_hits`, `Route.pair_blocks` |
| 割平衡与回路 · Cut balance and circuits | `Route.cut`, `Route.circuit`, `Route.two_arrows` |
| 失效匹配的回返路线 · Supported return walks | `Split.via_broken`, `Split.return_walk`, `Split.broken_walk`, `Split.rooted_walk` |
| 逐点覆盖及第三分支数 · Coverage and counting | `Split.coverage`, `Split.footprint_bound` |

有向圈分解、整块仅有两条分散路线的分类和端点度数推论为书面证明。独立复算覆盖霍夫曼–辛格尔顿图全部 2,100 张有序分支表，检验 1,312,500 对候选块，并在指定分块下核对 11,800 次直接分离后的回返路线。

The cycle decomposition, the two-route classification for an entire block and the endpoint-degree corollary are written proofs. Independent tests on all 2,100 ordered tables of the Hoffman–Singleton graph verify 1,312,500 block pairs and 11,800 directly separated pairs under fixed partitions.

## 复现 · Reproduction

从解压后的 routeincidence 目录执行下列命令。请安装 elan、Git 和 Python 3.10 或更新版本。首次构建需要联网获取 Mathlib 缓存。使用空构建目录可以从源文件重新核验全部模块。复用同一目录可在中断后继续。

Run in the extracted routeincidence directory with elan, Git and Python 3.10 or newer. Lean 4.19.0 and Mathlib v4.19.0 are pinned. Use an empty proof directory for a clean check. Lower the job count if memory is limited.

~~~sh
sha256sum -c SHA256SUMS
python3 -B checks/check.py
lake exe cache get
lake env python3 verify.py --jobs 4 --build-dir .proof
~~~

另附 Typst 源文件。PDF 可在页面顶部单独下载。Rebuild the PDFs using Typst 0.15.2 with Libertinus Serif, Liberation Sans, DejaVu Sans Mono and Noto Serif/Sans CJK SC.

~~~sh
cd papers
typst compile zh.typ Route_ZH.pdf
typst compile en.typ Route_EN.pdf
~~~

Zijia Zhang 发起并指导研究。ChatGPT 协助推导、计算、形式化与双语写作。工作稿未经同行评审，不主张优先权。

Zijia Zhang initiated and directed the project. ChatGPT assisted with derivations, calculations, formalization and bilingual drafting. This working manuscript has not been peer reviewed and makes no priority claim.
