# Study 889 · Exterior permutations and a bound on partners

[入口 · Overview](../../papers/889.md) · [中文](ZH.md) · [English](EN.md) · [中文 PDF](ZH.pdf) · [English PDF](EN.pdf) · [Archive](proof.zip) · [Digest](proof.zip.sha256)

## Statement

Assume a degree-57 diameter-two Moore graph with no Petersen subgraph. For the six closed rectangle types of [Study 887](../887/README.md), a rectangle has at most **874 partners**, improving [Study 888](../888/README.md). Partners have the same base and intersect, with distinct row sets and distinct column sets. The local result imposes no extra hypothesis on long pentagon positions or claw periods. At the minimum long pentagon count with all claw periods at most six, at least **22,575** based rectangles each have at least 41 partners. Neither optimality nor a positive global Petersen lower bound is claimed.

This is a research manuscript with a computer-assisted proof. The graph argument, finite generation and kernel-checked parts are separated below.

## Proof and verification map

[Lean source](P889.lean) · [Axiom report](build.log) · [Local geometry](grid.py) · [Census](census.py) · [Census log](census.log) · [Cross-check](check.py) · [Cross-check log](check.log)

- **Sections 2–6.** The manuscript uses the based grid and cell capacity of Studies 887 and 888. The local generator repeats the single-edge and pair tests, then imposes reciprocity and the two readings of the exterior matching. Test.freeImage proves preservation of availability assuming the stated injection and occupation properties. The permutation interpretation of a complete line and the passage to edge-disjoint cycles use the argument in the text.
- **Sections 7–10.** Count.localCost, siteSum and largeSum prove the local classifications and sums. Count.identity proves the slack identity, the defect bound and the implications of zero slack given a Book. Its inputs are slot and incidence identities after packet removal. In particular the putative bound on the partner count is not a Book field.
- **Sections 11–16.** The generators enumerate 720 double placements, 5,304 packets and all rooted selections above threshold. They check the mixed four-site obstruction and build numerical cases and exact-cover boards. They do not use a Petersen detector on partial graphs. Opposite diagonals are excluded because they force an explicit Petersen copy with the base. The census counts rooted records with multiplicities, without treating them as graph isomorphism classes.
- **Sections 17–20.** The 1,604 unmarked-site and 1,116 line cases reduce to numerical tuples, deduplicated as bins. Test.binsOK checks the numerical cut in each tuple. The 190 remaining inputs are separate boards. Every board stores its uncovered cells, an initial pool, tiles, and a list of completed selections with forbidden arc masks. A tile specifies its ID bit, four cells and compatible successors. Test.stopSound proves coverage for the least-uncovered-site branching relation. Test.boardsOK checks all 190 boards by ordinary kernel reduction. Every terminal selection must be excluded by a recorded line obstruction. Test.denySound and cycleCheck exclude both masks against the list of 28 directed cycles. Count.ceiling and allTypes combine the cases.
- **Section 21.** Count.many proves the count transfer from the listed inequalities. The global inequalities from Study 887 are used as hypotheses.

The Lean development is conditional on a Book and its Profile. The construction of those records from a graph, completeness of the generated placement and cycle lists, correspondence of completed selections with their failed lines, and the interpretation of the incidence data are justified in the text and by the generators. These bridges are not formalized from the definition of a Moore graph. The audit covers all 17 theorem declarations, including the finite checks. No external solver is trusted by Lean.

## Two computation paths

The census writes the embedded data declarations in memory and checks exact agreement with P889.lean. The cross-check reconstructs all packet placements by support, changes the order of selecting doubles and triples, compares the multiset of 5,832 rooted selections, checks short cycles by common neighbours and reconstructs four-site covers with a different branching order. It tests cycle decompositions using ordinary sets and directed walks. Both passes share basic definitions in grid.py and portions of the residual-site computation. Of the 2,910 surviving rooted selections, 1,604 fail the unmarked-site bound, 1,116 require six defects, 158 have no four-site cover, and 32 fail the final cycle test. Sections 7 and 19 give short hand checks of the two forbidden arc sets.

## Reproduction

Use the Lean 4.19.0 release (Linux x86_64 commit 6caaee842e94), Python 3.12.16, a POSIX shell and sha256sum. Download the archive and its adjacent digest.

```sh
sha256sum -c proof.zip.sha256
python3 -m zipfile -e proof.zip replay889
cd replay889
sh replay.sh
PAGES=1 sh replay.sh
```

[replay.sh](replay.sh) checks [SHA256SUMS](SHA256SUMS), recompiles and rechecks the data in an empty temporary directory and compares three logs byte for byte. The axiom audit permits only propext, Classical.choice and Quot.sound. Normal replay requires no network or Mathlib. The optional last command also regenerates both PDFs via [render.py](render.py) and compares 48 RGB page digests at 144 dpi with [visual.log](visual.log). This uses PyMuPDF 1.26.6, fonttools 4.61.1, DejaVu Sans, Sans Bold and Sans Mono and PyMuPDF's bundled Chinese font. Set DEJAVU to the font directory if required. Other fonts or releases may change the pixel digests.
