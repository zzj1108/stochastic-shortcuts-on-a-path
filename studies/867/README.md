# Study 867 · Verification guide

[Study page](../../papers/867.md) · [中文](ZH.md) · [English](EN.md) · [Lean](P867.lean) · [Package](proof.zip)

**核验结论**　同一中央爪的四条指定配对加两侧行标相同，或一处 H 度至少 53 加指定六步，都能定位彼得森副本。Lean 直接验证了相邻配对、四循环传播、禁止传回和 52 对的单表反例。未证明真实图中必有一次触发。

## Assumptions

[Study 866](../866/P866.lean) supplies the starting point for the host geometry, projections, saturation lemma and Petersen embedding. The file is self-contained with only Std. The host has symmetric, irreflexive triangle-free adjacency, at most one common neighbour for distinct vertices, and a selected common neighbour for every distinct nonadjacent pair. Flag specifies a centre x and three distinct neighbours i,u,v. A complete duplicate-free list of 56 labels is needed for the degree test. These local hypotheses hold in a hypothetical simple SRG(3250,57,0,1).

## Proof map

The namespace prefix is S867. The [build log](build.log) records the axioms of every theorem. W and U denote A and B in the manuscript. The H pair in a neighbouring claw is expanded into the two common-neighbour conditions in nearPair. The source D is required to be external.

| Sections | Lean declarations | What is checked |
| --- | --- | --- |
| 1–4 | Flag.triple, exactEdge, backSigma, sigmaBack, cover, embedding, realized | Host to table, unique projections and a transposition giving ten distinct vertices and the fifteen Petersen edges. |
| 5–7 | Flag.parent, onlyParent, dualH, dualV, adjacentExists, atVPair, atUPair, sparse, crossClaw | The two neighbouring records, equivalence with the central witnesses and the four specified steps. The final theorem uses the same k for both neighbouring outputs but allows different external parents. |
| 7–9 | Table.join, aligned, shift, clean, saturated, Flag.onePosition | The two arms imply b=s²k. The six-step path and degree at least 53 force the specific k into a transposition. |
| 10–11 | Table.fromSteps, orbit, avoid, splitOrbit, Flag.shared, reverseCharacterization, forceEight | Four paths force s⁸k=k with k outside the initial orbit. A shared external branch at opposite positions forces s⁴k≠k. The period cases use the power equalities and inequalities of cycle4 and cycle8. |
| 12–14 | Table.blocked, noReturn, blockEntry, noFirst, noBackLink, Flag.twoOrbits | Both forbidden entries and the conditional result for one or two length-four orbits with no length-eight orbit. The count condition is written as containment in the first two orbits. |
| 15–17 | Table.paid, crossStage, uniqueCharge, familyBounds, evenBounds | Each H charge determines its start and stage. Arithmetic bounds use the incidence and parity inequalities as inputs. |
| 19 | Witness.certificate | Finite Boolean test of all 56 labels, all 3136 ordered lookups in three projections and the four specified six-step paths with degrees 52. Checked with decide +kernel. |

**Boundaries.** The degree-sum argument, parity argument and reuse of [Study 865, Section 19](../865/EN.md) for allocation across flags are in the text. The bounds 192 and 189 do not have a single host-to-bound Lean proof here. The interpretations by least period, the absence of extra edges, monotonicity for selected pairs, and global claw multiplicity are manuscript arguments. No claim is made that a real claw realizes a model or must pass a test.

## The finite witness

For zero-based labels a,b the six-bit field at offset 6(56a+b) stores the remaining coordinate. The three tables use the coordinate orders ab, ac and cb. The kernel test checks the common hole pattern and verifies mutual lookup in the prescribed domains. A triple at a,b returns c through ab. Looking up a,c returns b and looking up c,b returns a. Conversely the two inverse tables recover their entries through ab. Thus the finite test checks all the data for (1) and uniqueness. The certificate is a closed Boolean computation. Its interpretation as a counterexample to the relaxed threshold is explained in Section 19.

[check.py](check.py) reconstructs full52 from smaller tables and compares all three packed integers. For each of the six examples it checks the projection domains, three readings, paths, charges, targets and the older degree test. The remaining five example tables are checked in Python. The checker also constructs the Petersen and Hoffman–Singleton graphs, rebuilds the ordered charts and counts distinct vertex sets. Neither small graph exercises a nonempty pair. The [log](check.log) reports the finite tables separately.

## Reproduction

Download proof.zip and proof.zip.sha256 from the study directory. Use a POSIX shell, sha256sum, Python 3.12.16 and the Linux x86_64 release of Lean 4.19.0, commit 6caaee842e94.

```sh
sha256sum -c proof.zip.sha256
python3 -m zipfile -e proof.zip replay867
cd replay867
sh replay.sh
PAGES=1 sh replay.sh
```

The [replay script](replay.sh) checks [SHA256SUMS](SHA256SUMS), recompiles in an empty temporary directory, runs the [independent arithmetic and graph tests](check.py) and compares the two logs byte for byte. No network or Mathlib is required. The axiom audit allows only propext, Classical.choice and Quot.sound. The last command additionally recreates both PDFs using [render.py](render.py) and compares the RGB digests of 48 pages at 144 dpi with [visual.log](visual.log). This requires PyMuPDF 1.26.6, fonttools 4.61.1, its matching DejaVu Sans, Sans Bold and Sans Mono font files and the Chinese font bundled with PyMuPDF. Set DEJAVU to the font directory if needed. Different builds or fonts may change the digests.
