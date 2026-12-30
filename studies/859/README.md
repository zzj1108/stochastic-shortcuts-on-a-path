# Study 859 · 同一基边的双向投影与彼得森副本下界

[中文](ZH.md) · [中文 PDF](ZH.pdf) · [English](EN.md) · [English PDF](EN.pdf) · [Lean](P859.lean) · [Build](build.log) · [Checks](check.log) · [Page digests](visual.log) · [Archive](proof.zip)

Zijia Zhang · 2026-12-30 · AI-assisted working paper, not peer reviewed.

## 研究结论

假设存在参数 (3250,57,0,1) 的简单强正则图。P 按顶点集计彼得森副本。沿用[第858篇](../858/ZH.md)的 W，对每张定向边辅助图去掉孤立点和单边分量，若保留 m 点则计 max(m−144,0)。Wz 对终点 z 的 57 个方向求和，W 对全部 185,250 个方向求和。

- **双向限制**　正反两向若各有 280 点、度数和至少 3136 的分量，第一格按重数的重合量至少 270 时，第二格重合量至少 101。若第一格投影逐格相同，第二格重合量至少 196。第9节给出其他规模的一般不等式。
- **局部条件**　若没有副本经过 z，则 Wz≥2198，且某个方向保留至少 273 点。若该点各方向的每个分量都不超过 272 点，还须 Wz≥7119。
- **全图条件**　10P + W ≥ 7,143,500，263,640P + 99,180W ≥ 708,169,995,000。未证明 W 的所需上界，未得到无条件正下界。
- **适用范围**　第19至21节展示了正反两向各有 3136 点分量的无三角形匹配例子。它含四圈，不能代替摩尔图。

## Proof interfaces

In the paper a flag has two cells. Its first and second projections have multiplicities f and g. Level k consists of the cells of multiplicity at least k. Paper levels start at one. The function `layer` uses zero-based indexing. For a selected union of components L is its degree sum and B is the sum of the largest even integers not exceeding the respective degrees. The single-chart bound for B and the joint overlap estimate are separate applications of the grid identity.

| Lean declarations in S859 | What is checked |
| --- | --- |
| cauchy, Grid.residual, Grid.young | Integer sum of squares and the bilinear estimate (6) using Grid.reg, Grid.moment and the 56 row and column sums. |
| Grid.jointLayer, Grid.sameLayer, Load.joint, Load.same, both280, same280 | Weighted combinations for two projections on a shared operator, layer summation and both concrete overlap thresholds. |
| layerMin, congestion, spillCell, spillTotal, layersProduct | Local counting implications of the fibre capacities and repetition surpluses. |
| Load.energy, Load.spectral, oneSlot, highSlot, Grid.integral, Grid.highIntegral | The spectral bound, both pointwise even-part inequalities and the first-level moment bounds. |
| few, refine272, Load.threshold, topRange, Support.cap272, Support.line | The 272-vertex bound and the linear estimate valid through 2341. |
| oddRow, originalBound, Star.demand, Star.small, Star.spread, Star.linear, Star.oneBig, Star.allSmall | Even parts of 55 entries of even total, original edge demand, regrouping consequences and vertex tests. |
| componentCap, Star.components, boundedComponents, global, consequences | Component and global summations under the stated incidence identities and numerical consequences. |
| Model.inverseOdd, noTriangle, east, north, spansEast, spansNorth | Finite checks on the explicit tables and integer generation of the even-row translations. |

The Lean file does not construct a host from the strongly regular parameters. The following mathematical inputs are proved or explained in the paper and supplied to Lean through records.

1. **Grid** uses the regularity and moment identities of M=2H+I for integer vectors plus linearity and row/column totals. Section 7 derives them by counting paths.
2. **Load** uses the two level arrays, the sizes, evenness, total degree and the summed edge-capacity charge of (4), as well as the layer-size product bound. **Support** adds the first level, the product and overlap refinements of (8), and the two bounds (11). The file checks local charging lemmas. It does not generate these data automatically from graph incidence. See Sections 6, 8 and 11.
3. **Original** takes lists of 55 loads with even total and the direct count. **Star** takes the common regrouping and the internal coefficient three. The last summation takes ten vertex incidences per copy. See Sections 2–5, 17–18 and the preceding [Study 857](../857/EN.md) and [Study 858](../858/EN.md).
4. The identification of the model translations with walks and the component orders is explained in Sections 19–21. The Python test constructs both full adjacency lists separately and counts the components.

## Reproduction

To check the downloaded archive place [proof.zip.sha256](proof.zip.sha256) alongside it and run `sha256sum -c proof.zip.sha256`. Extract the archive into an empty directory. Inside that directory use

```sh
sh replay.sh
PAGES=1 sh replay.sh
```

The first command checks [SHA256SUMS](SHA256SUMS), rebuilds the proof in a clean temporary directory and compares both text logs byte for byte. Use Lean 4.19.0 (Linux x86_64 release 6caaee842e94), Python 3.12, a POSIX shell and sha256sum. No Mathlib or network access is required. The [independent check](check.py) tests all 68 axiom reports against propext, Classical.choice and Quot.sound. It exercises the projections on selected subgraphs of the crossed graphs in 350 Hoffman–Singleton grids, reconstructs the explicit example and recomputes the arithmetic bounds. The actual square charts on that small host are empty.

The second command also rerenders 48 pages at 144 dpi and compares SHA-256 digests of their RGB samples with the archived log. This uses PyMuPDF 1.26.6, fonttools 4.61.1, the Chinese font bundled with PyMuPDF and DejaVu Sans, Sans Bold and Sans Mono. Set DEJAVU to the font directory if needed. Font or renderer changes can change page digests.

## 中文复核提示

核验包括整数双线性估计、双向重合下界、两段临界估计和全局计数推论。原图到网格算子、投影计数的整体装配、跨基边重新分组和副本关联数仍由正文论证。压缩包包含两份 PDF、双语正文、Lean 源码、复算程序、排版程序、核验日志和校验文件。在解压目录运行上面的命令即可。
