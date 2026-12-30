# Study 865 · Verification and reproduction

[Study page](../../papers/865.md) · [中文](ZH.md) · [English](EN.md) · [Lean](P865.lean) · [Package](proof.zip)

**已验证的核心结论**　给定满足原图邻接公理的旗、56 行的完备枚举和真实配对记录，若各来源的可用图都落在同一 56 圈上，每个来源还可有一条同奇偶位置的弦，则存在 28 个不同的彼得森顶点集。另有 55 或 56 个来源行各覆盖至少 52 个锚点的充分条件。尚未证明任何给定的假想原图必触发这些条件。

The host interface requires symmetric, loopless, triangle-free adjacency, at most one common neighbour for distinct vertices and a chosen common neighbour for every distinct nonadjacent pair. Only the root needs an enumeration of its 56 neighbours other than x. These properties hold at every flag of a hypothetical (3250,57,0,1) graph. No witness to the existence of such a host is assumed to have been found.

## Proof map

Names below omit the outer namespace S865. In the source, Flag.W is the second column V of the paper. The excess parameter W of Study 864 is unused.

| Sections | Lean declarations | Scope |
| --- | --- | --- |
| 2–3 | Flag.exactEdge, backSigma, sigmaBack, noFix, distinctTen, embedding, recover, twentyEight | Derangement from the host and a list of 28 pairwise different vertex predicates when σ is an involution. CopySet uses a ten-entry list without repetitions and the fifteen explicit edges. Girth excludes extra edges in the paper. |
| 4–6 | Flag.ends, next, previous, stepUnique, prevUnique, labelUnique, cover, exactTest | Constructs the directed step relation from adjacency, proves both permutation directions, the unique source and the inverse omission rule. |
| 7–9 | Flag.Seen.remaining, absent, kept, localForce, Flag.listSteps, cutMate, noLong | Seen accepts a symmetric subcollection of valid two-way steps. Local support, even parity and rank exclusion are proved. The iterated deletion procedure and summation of low-degree rows are in the paper. |
| 10 | Flag.RingOrder.ringForces, chordPure, chordForces, Flag.main | Position bounds and injectivity, a common cyclic order and at most one extra same-parity edge per allowed graph give the 28 distinct sets directly. |
| 11 | Flag.Seen.closed, exceptOne, oneCopy, denseCopies | Density means at least 52 distinct recorded endpoints for a source. The matching property follows from the step identities. One exceptional source is permitted for the single-copy test. |
| 12–13 | capacity, Flag.Seen.forward, carry, outsideSource, recoverDirection | Arithmetic from the arc total, then propagation and direction recovery given tightness. Tightness states no σ transpositions and coverage of every residual edge by σ. Deduction of tightness from the record count, reconstruction sufficiency and uniqueness are given in prose. |
| 14–18 | Examples.twoPaths, differences, checkOrder | Kernel reductions check the path, matching, difference and ordering inputs. Extension to the two permutation systems is proved in the paper and checked independently in Python. |
| 19–21 | Flag.ownerUnique, pairUnique, assignment, alternatives, aggregate | Unique per-pair owner and interpretation, then rounding with the global incidence and lower-bound sums as inputs. The summations and the ten claws per copy are proved in the paper. |

The conversion from chart edges to Seen uses the two crossed adjacencies in [Study 864](../864/EN.md). Computing a 9-core, proving which records actually survive and deriving a universal positive bound are outside the formal result.

## Independent checks

[check.py](check.py) verifies all [84 axiom reports](build.log) and produces [check.log](check.log). It reconstructs the two 56-row examples from finite inputs, checks every directed pair and tests all 756 single same-parity chord additions. At 1,484 records it recovers the example with two 28-cycles from its labelled pairs alone and rejects a zero-transposition completion of the single ring.

The six-row search tries all 265 derangements and all compatible choices of the six auxiliary permutations. It finds 1,680 systems. It tests 32 cuts on each of two record selections for the first 40 systems. The separate Petersen and Hoffman–Singleton runs check every ordered flag, the per-pair assignment and copy multiplicities. Their chart records are empty. These smaller instances and the abstract 56-row models do not establish realizability in degree 57.

## Reproduction

Download proof.zip and proof.zip.sha256 from the study directory. Use a POSIX shell, sha256sum, Python 3.12.16 and the Linux x86_64 release of Lean 4.19.0, commit 6caaee842e94.

```sh
sha256sum -c proof.zip.sha256
python3 -m zipfile -e proof.zip replay865
cd replay865
sh replay.sh
PAGES=1 sh replay.sh
```

The [replay script](replay.sh) checks [SHA256SUMS](SHA256SUMS), recompiles in an empty temporary directory, runs the [independent arithmetic and graph tests](check.py) and compares the two logs byte for byte. No network or Mathlib is required. The axiom audit allows only propext, Classical.choice and Quot.sound. The last command additionally recreates both PDFs using [render.py](render.py) and compares the RGB digests of 48 pages at 144 dpi with [visual.log](visual.log). This requires PyMuPDF 1.26.6, fonttools 4.61.1, its matching DejaVu Sans, Sans Bold and Sans Mono font files and the Chinese font bundled with PyMuPDF. Set DEJAVU to the font directory if needed. Different builds or fonts may change the digests.
