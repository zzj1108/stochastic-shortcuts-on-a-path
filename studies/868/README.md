# Study 868 · Verification guide

[Study page](../../papers/868.md) · [中文](ZH.md) · [English](EN.md) · [Lean](P868.lean) · [Package](proof.zip) · [Package digest](proof.zip.sha256)

**核验结论**　Lean 由原图的局部公理推出相邻爪上的受阻四循环，并在指定附加条件下构造彼得森副本。六条第四分支的精确环长限制还用到 Python 穷举。十二份补齐所选分支之间全部匹配的局部图均通过独立程序检查。全图四分之一上界的双计数见正文第 10–11 节。未证明真实摩尔图中存在传递环，也未推出无条件的 P≥1。

## Assumptions

The host setup and the six partner steps build on [Study 867](../867/P867.lean). The [Lean file](P868.lean) is self-contained and uses only Std. Host assumes symmetric irreflexive adjacency, no triangles, at most one common neighbour for distinct vertices, and a choice of common neighbour for every distinct nonadjacent pair. Flag specifies a centre x with distinct neighbours i,u,v. These local properties hold in any simple SRG(3250,57,0,1). The numerical budgets in the paper use degree 57. A four-cycle here is an orbit of a permutation, represented by a twelve-cycle on three branches of a claw.

## Proof map

The namespace is S868. The [build log](build.log) gives the axiom reports for 81 theorems. In Flag the manuscript's A and B points are W and U. The projected triple relation is step.

| Sections | Lean declarations | Scope |
|---|---|---|
| 2–4 | Flag.triple, Table.shift, orbit, avoid, rotate | Obtain the table from the host, transport the source, prove its eighth iterate returns and separate it from the starting orbit. |
| 5–6 | Table.unpack, triangle, both, extra | Derive both symmetric triples and additional H pairs in a four-to-four transfer. |
| 7–10 | Flag.crossing, Table.blockFirst, blockNext, flip, noTwo, Flag.stopOfFull, emit, uniquePair | Construct the neighbouring orbit on actual vertices, block LH at all four positions and recover the marks for a fixed oriented start. |
| 11–12 | Flag.counts | Deduce the numerical conclusions from supplied incidence inequalities and a budget of 1540. The paper proves the multiplicity and disjointness arguments. |
| 13–14 | Flag.parent, sameColumn, uniqueProjection, sumBound, phaseSum, oddLoad, seven | A coordinate cannot repeat on one external branch. For odd m use a list of 4m distinct labels of total phase 6m and a duplicate-free list of owned triples on those labels, each of phase sum 1 modulo 4. Deduce the strict load bound. The seven-branch arithmetic also takes the total load 24m as input. |
| 15–19 | Witness.balance, residues, templates, edgeCheck, sum4, sum6, period | Check the local balance implication, 24 residues, twelve colour assignments and 84 supplied transitions. Deduce the period constraint for a closed walk satisfying the edge congruences and the even parity hypothesis. |
| 22 | Flag.localCopy, realized, embedding | Given four complete starts, exclusion of period eight and absence of the specified neighbouring obstruction, exhibit ten distinct vertices and the fifteen Petersen edges. |

Sections 4, 9–12, 15–18 and 23 include arguments in ordinary mathematics. In particular the passage to unordered claws, the global incidence counts, completeness of the state enumeration and the permutation sign argument are not formalized end to end. The conditional copy theorem makes no assertion that its hypotheses must occur.

## Finite checks and data

[check.py](check.py) reconstructs the block from the moves, checks changes of reading order and enumerates all four-entry choices and their exact covers. It compares the reduced transitions with the Lean data, then searches walks with the actual colour order retained. The [independent log](check.log) reports both the 66-state reduction and the feasible lengths. The sharp six/seven distinction concerns the forced entries with coordinate uniqueness. It gives necessary lower bounds in a host.

The program decodes the twelve Lean assignments, constructs the sparse graphs and tests the adjacent orbits in all six leaf orders. It separately rebuilds twelve larger graphs from [matchings.txt](matchings.txt). For both families it checks degrees, triangles, quadrangles and the Petersen pattern at every possible root using uniqueness of common neighbours. These graph checks run in Python. The graphs do not supply common neighbours for every nonadjacent pair.

Each section of the matching data begins with m, the number b of selected branches and a word of 24m decimal digits in block order. Branches 0,1,2 are A,B,C. The digit h for a triple (a,u,c) places its witness at child c on branch 3+h. The next b(b−1)/2 lines give permutations from branch i to branch j for i<j in lexicographic pair order. Each line gives the images of 0 through 55 in the alphabet `0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrst`. For length 12 the enlarged graph uses seven external branches. No optimality is claimed for the enlarged graphs.

## Reproduction

Download proof.zip and proof.zip.sha256 from the study directory. Use a POSIX shell, sha256sum, Python 3.12.16 and the Linux x86_64 release of Lean 4.19.0, commit 6caaee842e94.

```sh
sha256sum -c proof.zip.sha256
python3 -m zipfile -e proof.zip replay868
cd replay868
sh replay.sh
PAGES=1 sh replay.sh
```

The [replay script](replay.sh) checks [SHA256SUMS](SHA256SUMS), recompiles in an empty temporary directory, runs the [independent arithmetic and graph tests](check.py) and compares the two logs byte for byte. No network or Mathlib is required. The axiom audit allows only propext, Classical.choice and Quot.sound. The last command additionally recreates both PDFs using [render.py](render.py) and compares the RGB digests of 50 pages at 144 dpi with [visual.log](visual.log). This requires PyMuPDF 1.26.6, fonttools 4.61.1, its matching DejaVu Sans, Sans Bold and Sans Mono font files and the Chinese font bundled with PyMuPDF. Set DEJAVU to the font directory if needed. Different builds or fonts may change the digests.
