# 57　摩尔子图的外部分层与嵌入约束

**Distance layers and constraints on embedded Moore graphs**

Zijia Zhang · Stochastic Shortcuts on a Path, LVII · 18 December 2026

[中文 PDF](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/main/embeddedmoore/papers/Embedded_ZH.pdf) · [English PDF](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/main/embeddedmoore/papers/Embedded_EN.pdf) · [Lean](EmbeddedMain.lean) · [核验记录](build-log.txt) · [完整证明包](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/raw/refs/heads/main/embeddedmoore/Embedded_Lean4.zip) · [复算](checks/check.py)

设母图为直径二的 $k$ 度摩尔图，且 $k=r^2+r+1$。考虑大小为 $r^2+1$、诱导子图为 $r$ 正则的点集。要求各点集互不相交，且不同点集之间没有边。每个这样的点集都属于唯一的极大分离族。任意 $2r$ 个两两分离的成员都能唯一补成 $2r+1$ 个。

若假设中的 57 度摩尔图含有 14 个两两分离的霍夫曼–辛格尔顿子图，就必有唯一的第 15 个。它们共同给出正交阵 $\mathrm{OA}(2500,15,50,2)$，从而给出 13 个两两正交的 50 阶拉丁方。分层参数与上界 15 见 Dalfó（2019）。上述推论不预设这些嵌入一定存在。

In a diameter-two Moore graph with $k=r^2+r+1$, consider mutually disjoint induced $r$-regular subgraphs of order $r^2+1$ with no edges between them. Each subgraph belongs to one inclusion-maximal family. Any family of size $2r$ extends uniquely to size $2r+1$. At degree 57, fourteen such Hoffman–Singleton subgraphs would force a fifteenth and a strength-two orthogonal array with 2,500 rows, 15 columns and 50 symbols.

| 结论 · Result | Lean 4.19.0 |
| --- | --- |
| 分层及局部匹配 · Layers and matchings | `Core.sizes`, `Core.fiber_matches`, `quotient57` |
| 唯一补全 · Unique extension | `Pack.fill`, `completion57` |
| 唯一极大族 · Unique maximal family | `Core.pack_iff`, `maximal57` |
| 正交阵 · Orthogonal array | `Core.array`, `array57` |

Lean 核验到正交阵的符号配对性质。拉丁方推论为书面证明。独立程序检查了霍夫曼–辛格尔顿图中全部 1,260 个四元分离五边形族，分别得到唯一补全。57 度仅核对商矩阵算术。

Lean verifies the orthogonal array through its pair property. Conversion to Latin squares is proved in prose. Independent checks include all 1,260 four-pentagon families in the Hoffman–Singleton graph and their unique extensions. For degree 57 the numerical check is restricted to quotient arithmetic.

## 复现 · Reproduction

从解压后的 embeddedmoore 目录执行下列命令。请安装 elan、Git 和 Python 3.10 或更新版本。首次构建需要联网获取 Mathlib 缓存。使用空构建目录可以从源文件重新核验全部模块。复用同一目录可在中断后继续。

Run in the extracted embeddedmoore directory with elan, Git and Python 3.10 or newer. Lean 4.19.0 and Mathlib v4.19.0 are pinned. Use an empty proof directory for a clean check. Lower the job count if memory is limited.

~~~sh
sha256sum -c SHA256SUMS
python3 -B checks/check.py
lake exe cache get
lake env python3 verify.py --jobs 4 --build-dir .proof
~~~

另附 Typst 源文件。PDF 可在页面顶部单独下载。Rebuild the PDFs using Typst 0.15.2 with Libertinus Serif, Liberation Sans, DejaVu Sans Mono and Noto Serif/Sans CJK SC.

~~~sh
cd papers
typst compile zh.typ Embedded_ZH.pdf
typst compile en.typ Embedded_EN.pdf
~~~

Zijia Zhang 发起并指导研究。ChatGPT 协助推导、计算、形式化与双语写作。工作稿未经同行评审，不主张优先权。

Zijia Zhang initiated and directed the project. ChatGPT assisted with derivations, calculations, formalization and bilingual drafting. This working manuscript has not been peer reviewed and makes no priority claim.
