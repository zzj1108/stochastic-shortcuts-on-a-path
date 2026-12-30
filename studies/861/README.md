# Study 861 · Core bounds for Petersen counts

[中文正文](ZH.md) · [English](EN.md) · [中文 PDF](ZH.pdf) · [English PDF](EN.pdf) · [Lean](P861.lean) · [Build log](build.log) · [Test results](check.log)

Zijia Zhang · 2026-12-31 · AI-assisted working paper, not peer reviewed.

## Result and scope

Assume a simple strongly regular graph with parameters (3250,57,0,1). Keep the definition of W in Studies 858–860. Write W(k) for the analogous sum of positive excesses over 144, applied to the k-cores of the retained charts. The paper proves

```
120P + 26W                         ≥ 325,113,750
120P + 3s W + (26−3s) W(s+1)       ≥ 325,113,750    for s=1,…,8
27(120P + 17W) + 40U               ≥ 27 × 322,335,000
```

Section 7 defines U using distinct intermediates. The third line refines the earlier count of starts. It uses the alternative charge bound from Study 860. The first two lines have their own chart estimates. None of the three inequalities proves an upper bound excluding P=0.

## What Lean verifies

[P861.lean](P861.lean) uses Lean 4.19.0 with Std. Its 71 theorems include reused arithmetic, grid and list results from Studies 859 and 860. Costs in the main argument are multiplied by 10,000. The first two results can be read starting with `S861.fromTraces`, `untouched` and `coreProfile`.

| Paper | Machine-checked step | Inputs that must be supplied |
| --- | --- | --- |
| 2–3 | `Reading.transfer`, `oddNeighbourhood`, `Base.demand` | Symmetric grid, congruent slot listings, 55 entries per incoming row with even total, route and direct counts |
| 4–6 | `parityList`, `mates`, `pairCount`, `manyCrossings` | The closure colouring as a simple graph in each colour, degree sums, lengths and the identity of the even-slot totals |
| 7–9 | `evenSlots`, `slotLoss`, `CoverStart.estimate`, `Cover.estimate`, `coverBound`, `collisions` | The full and outside demand inequalities, the alternative chart bound from Study 860, vertex incidences, grid first and second moments |
| 10–12 | `paired`, `Grid.young`, `weighted`, `Start.take` | Original paired loads, grid linearity, regularity and moment data, matching projections, layer masses and aggregate projection inequality |
| 13–15 | `localSquare`, `firstLayer`, `refineSum`, `boundary`, `low`, `upper`, `Core.estimate` | First-layer parity and size data, the rational weighted tests, residual refinement for orders 143–145 |
| 16 | `slope`, `deleted`, `Trace.chargeBound`, `Trace.stopped` | Deletion records and edge balance, stopping counts, current degree limits and the order of the surviving graph |
| 17–20 | `Base.estimate`, `fromTraces`, `untouched`, `coreProfile`, `thresholds`, `coreCounts`, `lowOnly`, `joint` | Counts of 92,625 bases and 185,250 charts, 15P incidences, transfer of prices, 56-fold reuse of the squared marks |

The `Core` record represents the stopping graph via its degree list and tests. It does not assert minimum degree. The equality of its excess with the full core excess is a graph argument in Sections 1 and 18. The `Trace` record uses the fact that every removed edge is counted once at its earlier endpoint and once as a lost neighbour. The `Base` record uses a starting cell's common pair of chart marks. The bridge from the host graph to these structures is given in the manuscripts. In particular the kernel has not constructed the five-cycle colouring, the sorting of flags or a peeling order from the strongly regular graph axioms. The coverage proof applies to any chosen subsets and the paper then minimizes.

## Reproduction

Download proof.zip and proof.zip.sha256 from the study directory. Use a POSIX shell, sha256sum, Python 3.12 and the Linux x86_64 release of Lean 4.19.0, commit 6caaee842e94.

```sh
sha256sum -c proof.zip.sha256
python3 -m zipfile -e proof.zip replay861
cd replay861
sh replay.sh
PAGES=1 sh replay.sh
```

The [replay script](replay.sh) checks [SHA256SUMS](SHA256SUMS), recompiles in an empty temporary directory, runs the [independent arithmetic and graph tests](check.py) and compares the two logs byte for byte. No network or Mathlib is required. The axiom audit allows only propext, Classical.choice and Quot.sound. The last command additionally recreates both PDFs using [render.py](render.py) and compares the RGB digests of 48 pages at 144 dpi with [visual.log](visual.log). This requires PyMuPDF 1.26.6, fonttools 4.61.1, its matching DejaVu Sans, Sans Bold and Sans Mono font files and the Chinese font bundled with PyMuPDF. Set DEJAVU to the font directory if needed. Different builds or fonts may change the digests.

The script runs exhaustive numerical checks over the finite order ranges, all critical first-layer sizes and all mark pairs. It also verifies the tail inequality. Two genuine smaller Moore graphs exercise only the direct colour. Random colourings and 104 synthetic peeling tests exercise separate accounting steps. No such tests establish realization of any degree-57 graph.

## 中文说明

主结论中 P 按顶点集计。建议先看正文第16至20节，再从 Lean 的 fromTraces 反向查阅。删点后每条删边的计数代价至多为三，配合临界阶数的整数残差估计得到两条主不等式。副本为零且 W 不超过 1300 万时，9 核超额须至少为 6,556,875。这里的数字是全部定向辅助图的超额之和。前述 W 的上限是额外条件。

五圈的着色构造、投影匹配、原图生成删点记录与重排恒等式仍由正文证明。独立复算涵盖有理数分段、首层规模、计数权配对、小图和模拟删点。复现包包含所有需要的源文件、日志及两份 PDF。
