# 66　从正交阵与十五个覆盖构造 57 度摩尔图的充要条件

**A criterion for building a degree-57 Moore graph from an orthogonal array and fifteen covers**

Zijia Zhang · Stochastic Shortcuts on a Path, LXVI · 18 December 2026

[中文 PDF](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/main/simultaneouscovers/papers/Array_ZH.pdf) · [English PDF](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/main/simultaneouscovers/papers/Array_EN.pdf) · [Lean](ArrayMain.lean) · [核验记录](build-log.txt) · [完整证明包](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/raw/refs/heads/main/simultaneouscovers/Array_Lean4.zip) · [复算](checks/check.py)

取正交阵 $\mathrm{OA}(2500,15,50,2)$，在各列符号集上分别给定霍夫曼–辛格尔顿图，在 2500 行上给定一张 42 正则图。将各行连接到其 15 个符号。所得图为 57 度摩尔图，当且仅当行图无三角形和四边形，且每列都将行图局部双射地映到该列符号图的补图上。由第 57 篇的补全结果，任何含有 14 个两两分离的霍夫曼–辛格尔顿子图的 57 度摩尔图都可这样恢复。

保留全部覆盖条件时，可用下表的邻接谱等价替换行图的短圈限制。本文没有证明所需输入存在，也未证明每个可能的 57 度解都包含这种分离族。

Given an $\mathrm{OA}(2500,15,50,2)$, put a Hoffman–Singleton graph on each alphabet and a 42-regular graph on the rows. Join each row to its fifteen entries. The assembled graph is Moore exactly when the row graph has no triangles or 4-cycles and each column projects it locally bijectively onto the complement of its symbol graph. By the extension result of Paper 57 this recovers every degree-57 Moore graph containing fourteen mutually separated Hoffman–Singleton copies.

With all covers imposed, the following adjacency spectrum of the row graph is equivalent to the short-cycle condition. Existence of the required data and whether all possible solutions contain such a family remain open here.

| 特征值 · Eigenvalue | 42 | 7 | 2 | −3 | −8 |
| --- | ---: | ---: | ---: | ---: | ---: |
| 重数 · Multiplicity | 1 | 980 | 315 | 420 | 784 |

| 结论 · Result | Lean 4.19.0 |
| --- | --- |
| 局部检验 · Local test | `partial_test` |
| 阶数与度数 · Order and degrees | `ArrayData.balance`, `ArrayData.order`, `ArrayData.regular` |
| 两个重构判据 · Reconstruction | `ArrayData.hits_iff`, `ArrayData.cover_iff` |
| 行距与符号重合 · Distances and agreement | `ArrayData.agreement` |
| 提取构造数据 · Extraction | `array_from_columns`, `array_from_pack57` |

Lean 以带分区的图表示组装后的输入。谱判据与小例子的分类为书面证明。独立程序穷举一个固定的五符号正交阵上全部 248,832 种带标号的列图选择，恰有两种能补成 7 度摩尔图。57 度仅核对谱的算术。

Lean models assembled inputs by a graph with a partition. The spectral criterion and small classification are proved in prose. For one fixed five-symbol array the independent check considers all 248,832 labelled choices of pentagons, of which exactly two extend to a degree-seven Moore graph. At degree 57 the numerical check covers spectral arithmetic only.

## 复现 · Reproduction

从解压后的 simultaneouscovers 目录执行下列命令。请安装 elan、Git 和 Python 3.10 或更新版本。首次构建需要联网获取 Mathlib 缓存。使用空构建目录可以从源文件重新核验全部模块。复用同一目录可在中断后继续。

Run in the extracted simultaneouscovers directory with elan, Git and Python 3.10 or newer. Lean 4.19.0 and Mathlib v4.19.0 are pinned. Use an empty proof directory for a clean check. Lower the job count if memory is limited.

~~~sh
sha256sum -c SHA256SUMS
python3 -B checks/check.py
lake exe cache get
lake env python3 verify.py --jobs 4 --build-dir .proof
~~~

另附 Typst 源文件。PDF 可在页面顶部单独下载。Rebuild the PDFs using Typst 0.15.2 with Libertinus Serif, Liberation Sans, DejaVu Sans Mono and Noto Serif/Sans CJK SC.

~~~sh
cd papers
typst compile zh.typ Array_ZH.pdf
typst compile en.typ Array_EN.pdf
~~~

Zijia Zhang 发起并指导研究。ChatGPT 协助推导、计算、形式化与双语写作。工作稿未经同行评审，不主张优先权。

Zijia Zhang initiated and directed the project. ChatGPT assisted with derivations, calculations, formalization and bilingual drafting. This working manuscript has not been peer reviewed and makes no priority claim.
