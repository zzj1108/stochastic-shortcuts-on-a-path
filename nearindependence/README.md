# 64　57 度摩尔图中 398 点独立集的扩充问题

**Extending independent sets of size 398 in degree-57 Moore graphs**

Zijia Zhang · Stochastic Shortcuts on a Path, LXIV · 18 December 2026

[中文 PDF](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/main/nearindependence/papers/Extension_ZH.pdf) · [English PDF](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/main/nearindependence/papers/Extension_EN.pdf) · [Lean](ExtensionMain.lean) · [核验记录](build-log.txt) · [完整证明包](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/raw/refs/heads/main/nearindependence/Extension_Lean4.zip) · [复算](checks/check.py)

假设存在 57 度直径二摩尔图。取其中的 398 点独立集 $S$，记 $b_x=|N(x)\cap S|$。

- 若每个外点满足 $b_x\le 8$，则 $S$ 恰有一个 400 点独立扩充，反之亦然。扩充由全图中 $b_x=0$ 的点组成。
- 若不能扩充，则有 26 至 57 个外点满足 $b_x>8$，且每个外点都满足 $b_x\in\{1,5,6,7,8,9,10,13\}$。

In a hypothetical degree-57 Moore graph of diameter two, an independent 398-set has a unique independent 400-set containing it if and only if each outside vertex has at most eight neighbors in the set. If there is no completion, between 26 and 57 outside vertices exceed that threshold. Each outside count then belongs to $\{1,5,6,7,8,9,10,13\}$.

| 结论 · Result | Lean 4.19.0 |
| --- | --- |
| 局部递推与小偏差排除 · Recurrence and exclusion of small entries | `Moore.gap_row398`, `Moore.exclude_low398` |
| 扩充充要条件 · Completion criterion | `Moore.completion_hits398`, `Moore.complete_iff398` |
| 两步估计 · Two-step bounds | `Moore.propagate398`, `Moore.negative_values398`, `Moore.positive_values398` |
| 超过八次的点数与允许值 · Counts and allowed values | `Moore.high_count398`, `Moore.unextendible_hits398` |

独立程序在两阶矩下枚举了 166,039 个频数向量。要求存在负偏差、没有偏差 8 且满足两步估计后，剩余 184 个候选。本文未证明不能扩充的情形存在，也未排除这种情形。

Independent checks enumerate 166,039 exterior histograms satisfying the two moments. Requiring a negative deviation, excluding the value 8 and applying local inequalities leaves 184 arithmetic candidates. Whether a nonextendible set can occur remains unresolved.

## 复现 · Reproduction

从解压后的 nearindependence 目录执行下列命令。请安装 elan、Git 和 Python 3.10 或更新版本。首次构建需要联网获取 Mathlib 缓存。使用空构建目录可以从源文件重新核验全部模块。复用同一目录可在中断后继续。

Run in the extracted nearindependence directory with elan, Git and Python 3.10 or newer. Lean 4.19.0 and Mathlib v4.19.0 are pinned. Use an empty proof directory for a clean check. Lower the job count if memory is limited.

~~~sh
sha256sum -c SHA256SUMS
python3 -B checks/check.py
lake exe cache get
lake env python3 verify.py --jobs 4 --build-dir .proof
~~~

另附 Typst 源文件。PDF 可在页面顶部单独下载。Rebuild the PDFs using Typst 0.15.2 with Libertinus Serif, Liberation Sans, DejaVu Sans Mono and Noto Serif/Sans CJK SC.

~~~sh
cd papers
typst compile zh.typ Extension_ZH.pdf
typst compile en.typ Extension_EN.pdf
~~~

Zijia Zhang 发起并指导研究。ChatGPT 协助推导、计算、形式化与双语写作。工作稿未经同行评审，不主张优先权。

Zijia Zhang initiated and directed the project. ChatGPT assisted with derivations, calculations, formalization and bilingual drafting. This working manuscript has not been peer reviewed and makes no priority claim.
