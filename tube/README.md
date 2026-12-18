# 34　三条随机捷径在共同开通概率区间附近的全局最优布局

**Global minimizers for three stochastic shortcuts near an interval of equal rates**

Zijia Zhang · Stochastic Shortcuts on a Path, XXXIV · 18 December 2026

[中文 PDF](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/main/tube/papers/Tube_ZH.pdf) · [English PDF](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/main/tube/papers/Tube_EN.pdf) · [Lean](TubeMain.lean) · [核验记录](build-log.txt) · [完整证明包](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/raw/refs/heads/main/tube/Tube_Lean4.tar.xz) · [复算](checks/check.py)

## 定理 · Theorem

在单位路径上放置三条独立开通、双向免费的捷径，最小化两独立均匀点间的平均最短距离。设存在同一个参考值 $r\in[0.24,0.26]$，使得

$$
\max_i |p_i-r|\le 10^{-8}.
$$

每个全局最优布局恰好使用四个站点。选定 $a<b<c<d$ 且 $b-a<d-c$ 的方向，按开通概率从低到高分配给 $ac,bd,ad$。标准坐标唯一。保留标签和方向时，两两互异、恰有两个相等、三个全等分别给出 2、4、12 个最优解。当条件中的不等式严格时，最优值可微当且仅当三条概率两两不同。

![Independent deviations from a common reference rate and the four canonical sites](papers/tube.svg)

The comparison covers all feasible layouts for every rate vector within sup distance $10^{-8}$ of the equal-rate segment. It does not cover the whole cube $[0.24,0.26]^3$. For instance, $(0.25999999,0.26000001,0.26)$ qualifies and $(0.24,0.25,0.26)$ does not. With the rates sorted as $p_0\le p_2\le p_1$, the unique canonical layout is $W(X)=((a,c),(a,d),(b,d))$. The endpoints stay within $24\cdot10^{-6}$ of the equal-rate optimum at the reference rate. For two sorted inputs the site displacement is at most 2700 times the sup distance, and reusing the old layout costs at most 97200 times its square above the minimum.

## 证明与核验 · Verification

| Sections | Sources | Result |
| --- | --- | --- |
| 2–3 | [TubeRates34](TubeRates34.lean), [Margin34](Margin34.lean), [Orient34](Orient34.lean) | Near-optimal comparison and all six matchings |
| 4 | [Range34](Range34.lean), [Merge34](Merge34.lean) | Eight slide certificates and removal of endpoint splits |
| 5 | [Track34](Track34.lean), [LeftGap34](LeftGap34.lean), [RightGap34](RightGap34.lean), [Sort34](Sort34.lean) | Tracking and positive assignment margins |
| 6–7 | [Curve34](Curve34.lean), [Class34](Class34.lean), [Value34](Value34.lean), [TubeMain](TubeMain.lean) | Uniqueness, exact count, derivatives and tie planes |

主定理在 LimitPath.Tube34 中。323 个 Lean 模块中，本轮编译 98 个，复用第 33 篇中 225 个相同模块及核验记录。479 条公理报告覆盖 442 个不同声明。独立脚本核对了 40 个状态成本和固定站点上的 135 组概率。

The 479 axiom reports involve only propext, Classical.choice and Quot.sound. The exact sample calculations do not enter the Lean proofs. The archive includes every project source dependency and the Mathlib manifest.

## 复现 · Reproduction

从解压后的 tube 目录执行下列命令。请安装 elan、Git 和 Python 3.10 或更新版本。首次构建需要联网获取 Mathlib 缓存。使用空构建目录可以从源文件重新核验全部模块。复用同一目录可在中断后继续。

Run in the extracted tube directory with elan, Git and Python 3.10 or newer. Lean 4.19.0 and Mathlib v4.19.0 are pinned. Use an empty proof directory for a clean check. Lower the job count if memory is limited.

~~~sh
sha256sum -c SHA256SUMS
python3 -B checks/check.py
lake exe cache get
lake env python3 verify.py --jobs 4 --build-dir .proof
~~~

另附 Typst 源文件、矢量图和绘图脚本。PDF 可在页面顶部单独下载。Rebuild the PDFs using Typst 0.15.2 with Libertinus Serif, Liberation Sans, DejaVu Sans Mono and Noto Serif/Sans CJK SC. The SVG is included. Its optional generator uses ReportLab.

~~~sh
cd papers
typst compile zh.typ Tube_ZH.pdf
typst compile en.typ Tube_EN.pdf
~~~

Zijia Zhang 发起并指导研究。ChatGPT 协助推导、计算、形式化与双语写作。工作稿未经同行评审，不主张优先权。

Zijia Zhang initiated and directed the project. ChatGPT assisted with derivations, calculations, formalization and bilingual drafting. This working manuscript has not been peer reviewed and makes no priority claim.
