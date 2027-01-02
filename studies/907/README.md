# Study 907 · Changing star centres in matching tables

[研究入口](../../papers/907.md) · [中文](ZH.md) · [English](EN.md) · [中文 PDF](ZH.pdf) · [English PDF](EN.pdf) · [Reproduction archive](proof.zip) · [Digest](proof.zip.sha256)

Zijia Zhang · 2027-01-02 · AI-assisted working paper, not peer reviewed. No claim of priority is made.

## What changes

Assume a degree-57 Moore graph of diameter two. Take the parity of the number of even rows as the adjacency bit of a table at its root. Toggle any cut at each root independently, then aggregate on the original vertex labels. Every vertex cover of this graph W needs **at least 828 different host vertices**. The number of stars may exceed the number of distinct centres.

A restriction retaining both choices of centre on each isolated edge gives an intermediate bound E ≥ 46,636. At this value the minimum representatives would leave one four-vertex path and 845 isolated edges. Sections 19–21 exclude the pattern by counting same-colour witnesses in closed neighbourhoods. If W has Q₀ edges with k disjoint ones selected, then 2Q₀−k ≥ 1,459, strengthened to 1,491 for k ≤ 914. The pattern gives 849.

A new decomposition in §§22–26 combines this count with paired restrictions. Use **Joint907.finalFloor** for the final bound. The theorem S907.floorE is the earlier intermediate step within this paper.

| Count | [Study 906](../906/EN.md) | Study 907 |
|---|---:|---:|
| E, rooted unordered triples with even permutation | ≥ 43,616 | **≥ 50,300** |
| S, rooted triples whose permutation is one 56-cycle | ≤ 95,051,384 | **≤ 95,044,700** |
| J, single rows over all odd pentagons with repetitions | ≤ 15,688,231,656 | **≤ 15,687,857,256** |

A table with all 55 rows even and no row transposition fits a partial graph with no triangles or squares. Completion would require 1,485 further branch-pair matchings. The row permutations on 56 labels and the turns on 55 row names have different cycle statistics.

Write D for the sum, over even triples only, of positions outside one longest cycle. Write P for Petersen copies counted by vertex set. Then D + 10P ≥ 150,900. In the notation of Studies 903–904 we also have 4H + 7L + 180P ≥ 13,275,714,700. No strict upper bound sufficient for positivity has been obtained for D or 4H + 7L. Host existence remains open.

## What Lean verifies

The eleven source files yield **280 theorem reports**, including **67 new ones**. The left column below points to code and the corresponding axiom report. The final column identifies inputs or interpretations justified in the paper. This is a conditional formalization. It does not construct every record from a bare graph.

| File and reports | Formal deductions | Written inputs and scope |
|---|---|---|
| [Cert.lean](Cert.lean) · [5](cert.log) | exactScan and price check both sets of 1,653 degree pairs in the kernel | §§7–11 derive probability charges from random orders, disjoint competitors, the survival estimate and integration. The checker independently expands the integrals and checks nonnegativity before natural subtraction |
| [Rank.lean](Rank.lean) · [15](rank.log) | evaluate, outsideSum, original, withMates, coverImpossible, room and pairBound | Test.leading uses the triangular restriction. Test.average supplies the order average from §§7–11. Layer57 records the host counts. Paired.select encodes the restriction of the complementary projection with the slot exchange absorbed in the right map |
| [P907.lean](P907.lean) · [17](study.log) | sparseCost, allCosts, universal, routed, floorE, totals, line, offSum and splitTest | §§14–18 supply greedy deletion counts, the tie rule in Erase907, path identification and disjointness. Enlarged and Routing give the padded cover and selections of distinct single-edge endpoints. Record ties these to the earlier census |
| [Bounds.lean](Bounds.lean) · [1](bounds.log) | scan checks two finite potentials for q from 0 to 360 | The low and high 12 bits of each 24-bit word store the two minima from §23. The second potential subtracts the fee down to zero. Only transition inequalities and the initial values are needed in Lean |
| [Joint.lean](Joint.lean) · [18](joint.log) | paired, entry, colourFloor, stronger, cost, charges, sumCosts, boot, joint, finalFloor, updated, tracks and longest | Colours supplies the graph interpretation of same-colour coverage, the walk moments, sign and imbalance estimates and unused energy. Batch supplies the deletion steps, local minima and covers including the four independent vertices. Ledger aligns them with the same W and census. The earlier Alignment and Earlier records translate track counts. In longest, put a longest nontrivial lap first when one exists. The estimate holds for any first lap |
| [Model.lean](Model.lean) · [11](model.log) | arc ownership, inversion, absence of fixed points and transpositions, least periods and sign arithmetic | §§27–28 translate uniform periods into cycle counts and realize the partial graph. The checker explicitly tests its short cycles. No assumption that this table extends to the host is used |

### Imported proofs

The unchanged [P903.lean](P903.lean) from [Study 903](../903/README.md) accounts for [55 reports](tracks.log). Four files from [Study 906](../906/README.md) contribute [73](base.log), [41](build.log), [3](bridge.log) and [41](new.log) reports respectively for [P904.lean](P904.lean), [P905.lean](P905.lean), [Bridge.lean](Bridge.lean) and [P906.lean](P906.lean). Their record assumptions remain in force. In particular Laws, Plane and Blocks supply the matrix laws, rank 1,520, mark identity and factorizations. The count of ten roots per Petersen copy is a graph interpretation of the census.

## Reproduction

Use Linux, Lean 4.19.0 with its standard library, Python 3.11 or newer and sha256sum. Run these commands from the directory containing the two archive files.

```sh
sha256sum -c proof.zip.sha256
python3 -m zipfile -e proof.zip replay907
cd replay907
sh replay.sh
```

The script checks [SHA256SUMS](SHA256SUMS) and rebuilds in a temporary directory. Expect “All 280 theorem reports and independent checks agree.” The [checker](check.py) matches each theorem with its axiom report. It permits only propext, Classical.choice and Quot.sound. It also compares the two integral formulas, tests 161,280 column orders, 48 paired projections and colour identities, enumerates 32,768 six-vertex supports, reconstructs the two arrays and tests the final integer bounds. See [check.log](check.log). These finite checks do not search the space of hypothetical Moore graphs.

To include the pages, run `PAGES=1 sh replay.sh` with PyMuPDF 1.26.6, fonttools 4.61.1 and the DejaVu Sans regular, bold and mono fonts in /usr/share/fonts/truetype/dejavu or set DEJAVU to their directory. [render.py](render.py) uses the Han font bundled with PyMuPDF. It rebuilds the 32 pages of each language from Markdown and compares their 144 dpi pixel digests with [visual.log](visual.log). Different font files or rasterizer versions may change pixels.
