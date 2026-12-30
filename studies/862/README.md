# Study 862 · Petersen completions from 9-cores

[中文正文](ZH.md) · [English](EN.md) · [中文 PDF](ZH.pdf) · [English PDF](EN.pdf) · [Lean](P862.lean) · [Build log](build.log) · [Test results](check.log) · [Rational intervals](bands.csv)

Zijia Zhang · 2026-12-31 · AI-assisted working paper, not peer reviewed.

## Results

Assume a simple strongly regular graph with parameters (3250,57,0,1). Count Petersen vertex sets by P. For each of the 185,250 oriented charts remove isolates and single-edge components. If m is the retained order, sum max(m−144,0) over charts to obtain W. Count a chart once toward N when its largest 9-core component has order 627 through 1830 and some 9-core component of order at least 627 has mean internal degree strictly greater than 15.

- A core edge determines a hexagon through the root. Equality of two row labels decides its completion. The third flag may lie outside the chart. Section 7 gives a pooled test on sets of flags at a common root.
- Every nonempty 9-core component has order at least 117. Each chart has at most 160 such components. Section 12 treats components using exactly ten rows.
- The two bounds below give different ways to force a positive count. No sufficiently strong upper bound on W, either alone or together with N, is proved.

```
1200P + 257W          ≥ 3,251,137,500
 120P +  24W + 1311N  ≥   325,113,750
```

If P=0 and W≤13,000,000, at least 10,003 charts qualify for N. Their chosen components witness at least 145,198 distinct nonterminal hexagons. The cap of 13 million is an additional hypothesis.

## Formalization boundary

[P862.lean](P862.lean) contains 160 theorem declarations in Lean 4.19.0 with Std, including adapted lemmas from Studies 859–861 and the separate interval proofs. Charges are scaled by one million. Policy A uses false and policy B uses true.

| Sections | Checked declarations | Required inputs or manuscript steps |
| --- | --- | --- |
| 2–3 | Reading.transfer, oddNeighbourhood, Base.demand | Grid construction, load lists, two readings, incidence and route totals |
| 4–7 | Sphere.noFour, centers, complete, checkRows, unions, globalRoots | Second-sphere matching and unique common neighbours. The pattern records rows and six children. The Petersen identification, six roots per hexagon and 60 positive edges per copy use the paper argument |
| 8–12 | twoSteps, lineBound, atCell, supportMoment, supportSize, minimumCase, capacity | Disjointness of two-step destinations, initial support size 73, moment identities, flag capacity and handshaking. The ten-row argument is a paper proof |
| 13–17 | compatible, paired, weighted, firstLayer, refineSum, boundary, low | Grid operator axioms, matching projections, sorted layers, first-layer parity and tests for degree lists |
| 18–19 | bandA0 through bandA11, bandB0 through bandB60, offerA, offerB, wholeA, wholeB, components | Block degree lists with the indicated weighted tests. The components result takes a largest component first and an indicator of the stated event |
| 20–22 | Trace.account, Base.estimate, globalBound, targetA, targetB, repetitions | Deletion ledger, budgets assigned to traces, ordering and transfer of the same charges, chart and edge counts, and multiplicity bounds |

The formal file proves the listed steps under their stated hypotheses. It does not construct the charts from an arbitrary graph satisfying the host axioms. In particular, globalBound takes the per-chart budgets and both transfer identities as arguments. The manuscript supplies the choice of policy, marks and lists and the identification of their sums with W, N and the copy count.

The table gives policy, inclusive lower and upper orders, mark and scale numerator and denominator. A blank upper limit means the degree-cap tail, with zero as a scale sentinel. Each finite interval uses a chord bound for a quadratic. The [independent program](check.py) recomputes the rates from the pivots, tests every finite order with rational arithmetic and checks both tail slopes. It also enumerates all full crossed edges on the Moore graphs of degrees 3 and 7. Both examples have only positive tests. The 104 synthetic graphs test deletion accounting alone.

## Reproduction

Download proof.zip and proof.zip.sha256 from the study directory. Use a POSIX shell, sha256sum, Python 3.12 and the Linux x86_64 release of Lean 4.19.0, commit 6caaee842e94.

```sh
sha256sum -c proof.zip.sha256
python3 -m zipfile -e proof.zip replay862
cd replay862
sh replay.sh
PAGES=1 sh replay.sh
```

The [replay script](replay.sh) checks [SHA256SUMS](SHA256SUMS), recompiles in an empty temporary directory, runs the [independent arithmetic and graph tests](check.py) and compares the two logs byte for byte. No network or Mathlib is required. The axiom audit allows only propext, Classical.choice and Quot.sound. The last command additionally recreates both PDFs using [render.py](render.py) and compares the RGB digests of 48 pages at 144 dpi with [visual.log](visual.log). This requires PyMuPDF 1.26.6, fonttools 4.61.1, its matching DejaVu Sans, Sans Bold and Sans Mono font files and the Chinese font bundled with PyMuPDF. Set DEJAVU to the font directory if needed. Different builds or fonts may change the digests.

## 中文说明

正文第 4 至 7 节给出逐边补全判据和跨基边计数，第 8 至 12 节限制核分量的规模与数量，第 19 至 22 节给出两条全局不等式。W≤12,650,340 足以推出 P≥1。尚未证明 W 满足该条件。

Lean 核验覆盖同排检验、投影矩估计、各规模区间及给定计数数据后的推导。原图如何生成这些数据、十点图的同构及重数、十行刚性和把预算分配给各张真实辅助图仍由正文证明。核验日志与独立复算可由复现包重建。
