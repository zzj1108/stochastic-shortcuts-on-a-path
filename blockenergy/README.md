# 68　摩尔图失配图的支数与局部度数乘积界

**A support–degree product bound for failed matchings in Moore graphs**

Zijia Zhang · Stochastic Shortcuts on a Path, LXVIII · 18 December 2026

[中文 PDF](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/main/blockenergy/papers/Energy_ZH.pdf) · [English PDF](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/main/blockenergy/papers/Energy_EN.pdf) · [Lean](EnergyMain.lean) · [核验记录](build-log.txt) · [完整证明包](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/raw/refs/heads/main/blockenergy/Energy_Lean4.zip) · [复算](checks/check.py)

假设存在 57 度直径二摩尔图。以任意根的 57 个第二层分支为顶点。每支等分成 $b$ 块，$1<b<56$。若两支间的匹配不保持分块，就在两支之间连边。记非孤立分支数为 $s$。对每个正度数 $g$ 均有

$$g(s-1)\ge 56.$$

The bound also holds with $g$ replaced by the number of branches supporting any one nonzero column of the commutator. A closed neighborhood meets each second-layer branch once when its center is in that layer. A second summation then gives the product inequality.

| 每支块数 · Blocks | 2 | 4 | 7 | 8 | 14 | 28 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 失配对下界 · General | 29 | 29 | 29 | 29 | 29 | 29 |
| 若有孤立支 · If $s<57$ | 30 | 33 | 40 | 45 | 54 | 56 |

- **支集乘积 · Support bound**　`Moore.support_product`
- **列与度数 · Columns and degrees**　`Split.visible_product`, `Split.degree_product`
- **失配对数 · Pair counts**　`Split.degree_floor`

独立程序核对 57 度的整数不等式，并在霍夫曼–辛格尔顿图上抽查 300 组分块，另外穷举带标记分支的乘积等号情形。第 1 节的取等描述和第 3 节的等号候选筛选为书面推论。

Independent tests cover the degree-57 arithmetic and 300 selected degree-seven systems, with a separate exhaustive search for marked equality cases on the Hoffman–Singleton graph. The description of saturation and the arithmetic screening of equality cases are written corollaries. No realization at degree 57 is claimed.

## 复现 · Reproduction

从解压后的 blockenergy 目录执行下列命令。请安装 elan、Git 和 Python 3.10 或更新版本。首次构建需要联网获取 Mathlib 缓存。使用空构建目录可以从源文件重新核验全部模块。复用同一目录可在中断后继续。

Run in the extracted blockenergy directory with elan, Git and Python 3.10 or newer. Lean 4.19.0 and Mathlib v4.19.0 are pinned. Use an empty proof directory for a clean check. Lower the job count if memory is limited.

~~~sh
sha256sum -c SHA256SUMS
python3 -B checks/check.py
lake exe cache get
lake env python3 verify.py --jobs 4 --build-dir .proof
~~~

另附 Typst 源文件。PDF 可在页面顶部单独下载。Rebuild the PDFs using Typst 0.15.2 with Libertinus Serif, Liberation Sans, DejaVu Sans Mono and Noto Serif/Sans CJK SC.

~~~sh
cd papers
typst compile zh.typ Energy_ZH.pdf
typst compile en.typ Energy_EN.pdf
~~~

Zijia Zhang 发起并指导研究。ChatGPT 协助推导、计算、形式化与双语写作。工作稿未经同行评审，不主张优先权。

Zijia Zhang initiated and directed the project. ChatGPT assisted with derivations, calculations, formalization and bilingual drafting. This working manuscript has not been peer reviewed and makes no priority claim.
