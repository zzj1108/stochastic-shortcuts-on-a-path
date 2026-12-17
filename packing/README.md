# 23　三条随机捷径的四端点分离尺度与三点布局代价

**Four-endpoint separation and the cost of three-site layouts for stochastic shortcuts**

Zijia Zhang · 2026-12-17 · Paper XXIII

[中文 PDF](papers/Packing_ZH.pdf) · [English PDF](papers/Packing_EN.pdf) · [连续定理](PackingMain.lean) · [有限定理](Finite23.lean) · [Build log](build-log.txt) · [Checksums](SHA256SUMS)

## 主要结论 · Results

在单位区间上放置三条独立、等概率开通的免费捷径，允许重复边、自环和共端点。目标是最小化两个独立均匀点之间的期望最短距离。下列结论对所有 $0<p\le 1$ 成立。

- **三点限制**　若所有端点至多占据三个位置，最优代价比无限制时高出至少 $p^3/1000$，至多 $96p^3$。上界针对受限问题的最优值。
- **四端点分离**　距最优值不超过 $p^3/4000$ 的布局中，必能选出四个端点，相邻位置的差均大于 $p/100000$。精确最优布局无法把三段间距都提高到严格超过 $384p$。
- **有限路径**　将三条不同的非边作为单位长度捷径。若 $np^2\ge180000$，任一最优布局都有四个端点，相邻编号差均大于 $np/100000$。此条件只保证充分性。

On the continuum interval with three independent, equally likely zero-cost shortcuts, the cost of restricting the six endpoints to at most three sites has order $p^3$. The best minimum spacing attainable by choosing four endpoints of an optimum has order $p$ as $p$ tends to zero. The packing lower bound tolerates objective error $p^3/4000$. It allows repeated sites and does not classify all minimizers.

For an $n$-vertex path with three distinct unit-length nonedges, normalize the expected ordered distance sum by $n^3$. If the excess over the finite optimum is at most $\varepsilon$, then $n\ge5$ and $45p/n+\varepsilon\le p^3/4000$ suffice for four endpoints with successive gaps above $np/100000$. The exact-optimum condition above follows by taking zero error.

## 证明索引 · Proof map

| 结果 · Purpose | Module | Declarations |
| --- | --- | --- |
| 跨序比较 · Crossing the third leaf | [Curves23](Curves23.lean) | `free23`, `H_avg23`, `split_pair23` |
| 三种开通层 · State identities | [Spokes23](Spokes23.lean) | `star_states23`, `twin_states23` |
| 拆分收益 · Splitting gain | [Split23](Split23.lean) | `twin_gap23` |
| 三点分类 · Three-site reduction | [Support23](Support23.lean) | `floor23`, `classify23` |
| 反向扰动 · Reflection | [Mirror23](Mirror23.lean) | `opposite_box23`, `E_mid23` |
| 比较布局 · Competitors | [Budget23](Budget23.lean) | `three_loss23`, `high_S23` |
| 区间覆盖 · Greedy covering | [Greedy23](Greedy23.lean) | `greedy23`, `compress23` |
| 上界 · Upper estimates | [Scale23](Scale23.lean) | `cubic_upper23`, `packing_upper23` |
| 连续主定理 · Theorems A and B | [PackingMain](PackingMain.lean) | `cost_order23`, `packing23`, `sharp_packing23` |
| 有限主定理 · Theorem C | [Finite23](Finite23.lean) | `finite_near23`, `finite_packing23` |

The 142 inherited Lean sources are unchanged from the dependency graph in [Paper XVII](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/releases/tag/paper-17-v1). The ten modules above are new. In [Model.lean](Model.lean), `graph` connects the recursion to graph distance and `ordered_sum` gives the normalization. [Optimum.lean](Optimum.lean) defines `Best` and `Near`. [Relative.lean](Relative.lean) provides `scaled_transfer`.

## 复现 · Reproduction

解压后在含 `lean-toolchain` 的目录执行以下命令。首次安装 Mathlib 依赖需要网络。压缩包含本项目的全部 Lean 源码，不含 Lean 可执行文件或 Mathlib 缓存。

Run in this directory with elan and Python 3.10 or newer. The first command downloads dependencies and their cache. The included manifest pins Mathlib v4.19.0. The verifier uses Lean 4.19.0 and defaults to a temporary build directory.

```bash
lake exe cache get
lake env python3 verify.py --jobs 4 --build-dir .proof
python3 checks/audit.py
```

Use a fresh build directory for a clean run. Reusing the directory resumes a check with matching source, manifest, Lean version and dependency digests. The shipped [log](build-log.txt) contains 281 axiom reports for 269 distinct declarations across 152 modules. Only `propext`, `Classical.choice` and `Quot.sound` occur. Axiom reports count printed checks, not theorems.

[Independent audit](checks/audit.py) uses rational distances, polygon clipping and affine integration, with no Lean output as input. Compare with [audit.txt](checks/audit.txt). Both manuscripts use Typst 0.15.2, Libertinus Serif, Liberation Sans and Noto CJK SC. Compile [zh.typ](papers/zh.typ) and [en.typ](papers/en.typ) from the papers directory.

Zijia Zhang initiated and directed this work. ChatGPT assisted with formulation, derivations, Lean proofs, computation, illustration and bilingual writing. Working manuscript without peer review or a priority claim.
