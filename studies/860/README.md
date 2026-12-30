# Study 860 · Verification and reproduction

[中文正文](ZH.md) · [English paper](EN.md) · [中文 PDF](ZH.pdf) · [English PDF](EN.pdf) · [Lean](P860.lean) · [Build log](build.log) · [Checks](check.log)

Zijia Zhang · 2026-12-31 · AI-assisted working paper, not peer reviewed.

## Scope

In a hypothetical simple strongly regular graph with parameters (3250,57,0,1), P counts Petersen vertex sets. The two inequalities use the excess W defined in Study 858 and the number J of distinct starts defined in Section 17.

```
120P + 27W       ≥ 322335000
120P + 17W + 80J ≥ 322335000
```

If P vanishes, W is at least 11,938,334. The independent upper bound of 23,937,264,000 leaves a gap. No unconditional positive lower bound for P is claimed.

## Lean entry points

The proof in [P860.lean](P860.lean) uses Lean 4.19.0 with Std. It includes 67 theorems, including elementary finite sum results and the grid estimate adapted from Study 859. Costs are integer hundredths. The central statement is `S860.fromLists`. It derives both bounds from the following inputs.

- `BaseData` describes one unoriented old grid. The starts have distinct identifiers. Each slot carries one common nonnegative load, two component marks, and two indicators of membership in components of order at least 401. The start has two dominating chart marks and total load at most 55. The other listing groups loads at each of 3136 intermediates into 55 entries of even total. It supplies the total number of indirect routes and the equality of even-part sums under regrouping. The squared products of the chart marks sum to the product of the two side totals.
- `Bundle` describes the retained components of one oriented chart. Each `Piece` gives the load list, bounds 0 through 54, its size class and the corresponding rational version of the weighted estimate (7). The square of the chart mark is bounded by the sum of the squared component marks. When the total order is small, a single union also supplies (7) with matching size and charge totals.
- Input lists have 92,625 old bases and 185,250 oriented charts. The copy count over old bases is 15P. Both charge totals are preserved and squared chart marks are counted 56 times.

The two listings are connected by these precise identities. Constructing the listings from one graph, including consistency of the marks and indicators with the actual components, is a paper argument. In particular, no existence of such a graph or of nonempty data satisfying the interfaces is assumed as a new Lean axiom.

| Paper | Checked deduction | Input supplied by the paper |
| --- | --- | --- |
| 1–5 | `Reading.transfer`, `capBlock`, `oddNeighbourhood`, `Old.demand` | Coordinate grids, the rectangle/copy bijection, routing, flag degrees, handshake and regrouping |
| 6 | `defect`, `spillCap`, `globalUpper` | Leaf and high-vertex counts, arc totals, the 30P oriented incidence count |
| 7–9 | `Grid.young`, `Grid.weightedLayer`, `weighted`, `prefixWeight`, `subsetWeight` | Grid regularity, linearity and second moment, sorted matching projections, their square sums and aggregated charge inequality |
| 10–13 | `lightData`, `heavyData`, `Piece.bounds`, `Bundle.first` | Rational tests (7) for each indicated list and union |
| 14–16 | `greedy`, `Start.first`, `Reading.markProduct`, `oldEdgeLoss`, `edgeBound` | The rectangular indexing and the chart marks used at each start |
| 17–18 | `Start.second`, `Old.second`, `Bundle.second`, `fromLists`, `consequences`, `witness13` | The incidence identities listed above |
| 19 | Counting argument in the manuscript | Each unoriented pentagon admits at most five choices of old edge |

The auxiliary records `Edge` and `Chart` package intermediate inequalities. The constructions `Old.asEdge` and `Bundle.asChart` prove their required bounds before `fromLists` invokes `globalBounds`. The formalization stops at the graph-to-data interface. The sorting and matching argument behind the inputs to `weighted` is given in Sections 8 and 9.

## Reproduction

Place the published ZIP and its separate checksum in one directory. Run the following in a POSIX shell with Lean 4.19.0 (Linux x86_64, commit 6caaee842e94), Python 3.12 and sha256sum.

```sh
sha256sum -c proof.zip.sha256
python3 -m zipfile -e proof.zip replay860
cd replay860
sh replay.sh
PAGES=1 sh replay.sh
```

[replay.sh](replay.sh) verifies [SHA256SUMS](SHA256SUMS), compiles in a clean temporary directory and compares the two text logs byte for byte. No network or Mathlib is needed. [check.py](check.py) audits the printed axiom lists against propext, Classical.choice and Quot.sound. It independently checks the rational endpoints and the linear tail, the paired charges, rectangular examples and constants. In the 350 oriented Hoffman–Singleton grids all genuine loads vanish. Nonzero tests use an artificial cyclic target rule and subgraphs with the square condition dropped. They do not simulate a degree-57 example.

The last command also rebuilds the PDFs with [render.py](render.py) and compares all 48 page digests at 144 dpi with [visual.log](visual.log). Use PyMuPDF 1.26.6, fonttools 4.61.1, the bundled Chinese font and DejaVu Sans, Sans Bold and Sans Mono. Set DEJAVU to their directory if needed. Font substitutions or different renderers may change RGB digests.

## 中文复核说明

建议从 `S860.fromLists` 反向查阅。原网格的需求、逐起点截断、每个起点只计一次、分量的分段估计和全图求和已经连在一起。无四圈条件如何生成网格矩恒等式，换基如何给出同负载旗，匹配投影如何形成加权估计所需的输入，以及全图的重排计数，仍由正文论证。Lean 尚未从强正则图公理端到端构造这些对象。

复现包中含两份 PDF、双语正文、Lean 源码、独立复算与排版程序、日志和校验文件。上面的命令可用于重新编译和逐页比对。第19节从起点数换算为五圈数的步骤仅在正文给出。
