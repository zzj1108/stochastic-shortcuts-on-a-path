# Study 866 · Proof map and reproduction

[Study page](../../papers/866.md) · [中文](ZH.md) · [English](EN.md) · [Lean source](P866.lean) · [Package](proof.zip)

**核验结论**　固定一个爪。若三种读法的完整配对端点总数超过 8,848，或五个指定位置的度数各达到 53，就能得到一个含十个互异顶点、十五条指定边的彼得森子图。未证明真实图中必有这样的爪，也未证明 4,424 为最优上界。

## What is counted

A position consists of one reading and one row label. In each reading count an unordered anchor pair once. Separate sources cannot use the same pair. Different readings can count the same unordered pair of labels in their own coordinates. For a given reading the degree sum counts each pair twice. Thus 4,425 pairs suffice to pass the strict threshold of 8,848 incidences. The letter W in the Lean code denotes reading L, unrelated to the excess parameter in [Study 864](../864/EN.md).

The public build uses one self-contained Lean file. The host geometry, finite-list lemmas and ten-vertex pattern reuse parts of [Study 865](../865/P865.lean). The proof begins with symmetric, irreflexive triangle-free adjacency, at most one common neighbour for distinct vertices, a selected common neighbour for distinct nonadjacent vertices, an ordered claw and, for degree counts, a complete duplicate-free list of 56 rows. These assumptions hold at every claw of a hypothetical degree-57 Moore graph.

## Lean declarations

Names omit S866. See the [axiom report](build.log).

| Sections | Declarations | Verified content |
| --- | --- | --- |
| 1–5 | Flag.sigmaEdge, exactEdge, backSigma, sigmaBack, noFix, next, previous, cover, triple, Table.turn | Matching from host adjacency, all three table projections, unique completions and invariance of the table laws under rotation. |
| 6–10 | Table.hf, hb, vf, vb, wb, bridge, locate, five | Propagation, rigidity of the four-cycle and the identified transposition. The locator takes E(k,z,s(z)), which already implies that z lies outside a transposition. |
| 11–13 | Table.consecutive, separated, p04578, p01234, p01567 | Forbidden clean patterns under zero transpositions. The latter two patterns admit a four-cycle exception. |
| 14–16 | Table.transition, ring12, budget, saturated, localBound, listBound, noSwapBound, force | Kernel checks of the two finite implications, degree loss, telescoping over the row permutation, and the full incidence bound. No numerical solver is needed. |
| 2, 9, 16 | Flag.distinctTen, embedding, main, fivePositions, fiveDegrees | Host-level production of a ten-point Petersen edge set under the three respective hypotheses of high incidence, clean positions and high local degrees. |

The table-to-chart interpretation, identification of actual rerootings, conversion to unordered pair counts, monotonicity under selection, exclusion of extra edges and global claw multiplicities are in the manuscripts. The formal proofs take full-table counts, not a peeling computation. The distribution of surviving 9-core records and the unconditional existence of a positive certificate remain open.

## Checks independent of the proof

[check.py](check.py) audits all 95 axiom reports and writes [check.log](check.log). It computes an integer potential by relaxation in reverse edge order and compares it with the packed base-eight integer in Lean. It checks the 512 transitions and all 4,096 short circular words.

The two 56-label examples are finite projection tables. For Section 17 the 68 triangle representatives are in seeds. For Section 18 the two input tables are core16 and core8. These are explicit witnesses checked without the search software used to find them. Every ordered projection is compared with its prescribed domain. The first example attains 1,484 pairs in both opposite readings with zero swaps. The second has two swaps and passes the five-position test at label 0. Neither example is a claimed host or a claimed 9-core realization.

The two small host checks build the tables again at every ordered claw, check the reversal and both cyclic changes of root against the transported tables and count the ten-vertex sets with their multiplicities. Their paired-record counts are zero.

## Reproduction

Download proof.zip and proof.zip.sha256 from the study directory. Use a POSIX shell, sha256sum, Python 3.12.16 and the Linux x86_64 release of Lean 4.19.0, commit 6caaee842e94.

```sh
sha256sum -c proof.zip.sha256
python3 -m zipfile -e proof.zip replay866
cd replay866
sh replay.sh
PAGES=1 sh replay.sh
```

The [replay script](replay.sh) checks [SHA256SUMS](SHA256SUMS), recompiles in an empty temporary directory, runs the [independent arithmetic and graph tests](check.py) and compares the two logs byte for byte. No network or Mathlib is required. The axiom audit allows only propext, Classical.choice and Quot.sound. The last command additionally recreates both PDFs using [render.py](render.py) and compares the RGB digests of 42 pages at 144 dpi with [visual.log](visual.log). This requires PyMuPDF 1.26.6, fonttools 4.61.1, its matching DejaVu Sans, Sans Bold and Sans Mono font files and the Chinese font bundled with PyMuPDF. Set DEJAVU to the font directory if needed. Different builds or fonts may change the digests.
