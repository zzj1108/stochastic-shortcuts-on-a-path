# Study 869 · Verification guide

[Study page](../../papers/869.md) · [中文](ZH.md) · [English](EN.md) · [Lean](P869.lean) · [Package](proof.zip) · [Package digest](proof.zip.sha256)

**核验结论**　给定十条指定分支，存在含它们的十八分支集合，可由涉及这十八条分支的全部匹配恢复其他匹配。另有十二个指定接法在最后一步强制一个彼得森副本。若某根首轮剩余错误格的十六分支平均值不超过 684，则至少 3695 个副本经过该根。未证明这样的根一定存在。十二张图是独立的局部构造。

## Observations and assumptions

The host is a hypothetical simple SRG(3250,57,0,1). All child identities and their branches are fixed. A revealed set includes every matching with **at least one endpoint branch** in that set. The theorem permits choosing the extra branches using the graph. The ten internally matched branches of [Study 868](../868/README.md) alone do not supply these observations.

The [self-contained Lean file](P869.lean) uses Std. The namespace is S869. The [build log](build.log) contains 57 axiom reports. Layer assumes the partition into branches, perfect matchings, no triangles, uniqueness of common neighbours, and a common neighbour for nonadjacent children in different branches. Section 2 derives these from the host. The branch count and the size of the host enter the counting arguments separately.

| Sections | Lean declarations | Inputs and conclusions |
|---|---|---|
| 2–5 | Layer.path, interior, transport, collision, propagation | Construct the path permutation with inverse, recover a terminal child from two consecutive arcs, and obtain b+1 distinct unresolved incidences from a stable open row. Stable.alt encodes the alternative left by singleton propagation. |
| 6–7 | Count.integerLine, line, secant, size16 through size18, threshold16 through threshold18 | Given the four degree lists in Profile, their moment budgets and the slot bound, prove the three failure thresholds. |
| 8–11 | Layer.collision, Count.doubleHit, overlap | Check local uniqueness and the integer bound for positive hit counts. The paper counts the fibres, including the threefold contribution of each rooted copy. |
| 12–14 | Polynomial.cycleRows, pathRows, minimal, free, four, eight, ten, useEntry | Check packed polynomial inequalities for all indicated component sizes, and 470 bounds indexed by overlap and swap counts. |
| 15–17 | Count.major, seed0, seed4, seed8, seed10, minor, lower, globalBound, Polynomial.envelope, tight | Deduce the success fractions and Petersen inequalities given event counts, weights and their budgets. The paper double counts survivors and identifies the weights with independent-set counts. |
| 18–21 | Layer.realPossible, force, crossing, twoForced, Data.forced3 through forced14 | Derive the forced six-cycle and three pairs of opposite children on distinct branches. Check a two- or three-step exclusion for each of 1320 alternative cells, and the crossed equalities. |

The formal development checks these components. It leaves the combinatorial assembly in the paper, including the algorithm invariant, passage to the numerical lists, coefficient interpretation of the guarded integer encoding and global double counts. The graph files, full matching existence, exact copy counts in the finite examples and correspondence with the packed inputs are tested separately in Python. No full graph or unconditional positive count is asserted.

## Data and independent checks

[old.txt](old.txt) is the unmodified [matching file from Study 868](../868/matchings.txt) at commit 4449ef9405d40719d15bbdd754ee068b53d10a01. Each case starts with ring length m, old branch count b and the colour word. Old branch pairs follow in lexicographic order i<j. A line gives the 56 images indexed from zero in the alphabet `0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrst`.

[joins.txt](joins.txt) has one block for each length 3 through 14. Each header gives m, b, the old branch h and indices p,q,r,s as in Section 20. The next b lines are maps U to the old branches in index order, followed by b maps from V and one final U to V permutation. Only the last line is withheld for the forcing test. [graphs.py](graphs.py) reconstructs both graphs per case, checks degrees and short cycles, tests every possible Petersen root and requires ten detections per vertex set. It checks the two singleton rows before reading the last permutation. See [graphs.log](graphs.log).

[encode.py](encode.py) derives the embedded Lean records from the files, packing indices in six bits and branch pairs in two four-bit fields, lowest index first. [check.py](check.py) compares that encoding with the source, audits the theorem reports, repeats the polynomial computations using integer vectors, and checks the incidence constants. See [check.log](check.log). The search procedure is unnecessary for verification.

## Reproduction

Use the Lean 4.19.0 release (Linux x86_64 commit 6caaee842e94), Python 3.12.16, a POSIX shell and sha256sum. Download the archive and its adjacent digest.

```sh
sha256sum -c proof.zip.sha256
python3 -m zipfile -e proof.zip replay869
cd replay869
sh replay.sh
PAGES=1 sh replay.sh
```

[replay.sh](replay.sh) checks [SHA256SUMS](SHA256SUMS), recompiles and rechecks the data in an empty temporary directory and compares three logs byte for byte. The axiom audit permits only propext, Classical.choice and Quot.sound. Normal replay requires no network or Mathlib. The optional last command also regenerates both PDFs via [render.py](render.py) and compares 48 RGB page digests at 144 dpi with [visual.log](visual.log). This uses PyMuPDF 1.26.6, fonttools 4.61.1, DejaVu Sans, Sans Bold and Sans Mono and PyMuPDF's bundled Chinese font. Set DEJAVU to the font directory if required. Other fonts or releases may change the pixel digests.
