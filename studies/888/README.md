# Study 888 · Simultaneous completion for closed rectangles

[入口 · Overview](../../papers/888.md) · [中文](ZH.md) · [English](EN.md) · [中文 PDF](ZH.pdf) · [English PDF](EN.pdf) · [Archive](proof.zip) · [Digest](proof.zip.sha256)

## Result and hypotheses

For the six closed rectangle types of [Study 887](../887/README.md), assume a hypothetical Moore graph of degree 57 and diameter two with no Petersen subgraph. Partners share a cell on the same base and change both support sets. Every rectangle has at most **876 partners**, previously 882. At most five doubles can have 24 singleton partners at each end. The additional hypotheses of minimum long pentagon count and no claw period above six give at least **22,521** based rectangles with at least 41 partners each. This leaves the global positive Petersen lower bound open.

For the specific 816 singleton partners in Study 887, 29 specified partners already obstruct completion with the central rectangle fixed. Passing the row intersection test alone requires exactly 12 deletions. The simultaneous row and column tests require at least 15. Thus at most 801 of those original partners can remain. The deletion obstruction also applies if a completion may have Petersen copies. No sufficiency of 15 deletions or optimality of the ceiling is asserted.

## Proof map

[Lean source](P888.lean) · [Axiom reports](build.log) · [Cross-check](check.py) · [Cross-check log](check.log)

The source uses Lean 4.19.0 with Std only. It checks 43 theorem declarations. All concrete reductions use ordinary kernel evaluation. The records below are explicit mathematical interfaces. The text and the two data generators supply the interpretation of the data in graphs.

- **Grid** proves the internal obstruction and the common residual label requirement from a local graph, injection and the specified behaviour of occupied labels. The internal obstruction is adapted from Study 887. The statement about the two labels at the small witness is a separate finite check.
- **Repair** verifies coverage lower bounds on the row masks. The actual 12-deletion list is replayed by the seed program.
- **Charges** checks the 35 concrete price records, all 5,250 options and all 850 possible ID loads. The theorem fifteen gives a lower bound for any deletion list satisfying at least one full option per event. Duplicate-free lists represent deletion sets.
- **Search** verifies the rooted recursion on 18 explicit tables of neighbour bitsets and record masks. The theorem coverage covers stopping at intermediate cliques. The restriction theorem uses the resulting bound for a family represented by one of these searches, with a separate trivial case for at most two doubles.
- **Loss** derives the local charge, sum identities, the ceiling on a 36-cell Book and the all-types reduction. A Book requires the endpoint and overlap totals, the representation of the selected doubles and coverage of blocked sites. The theorem many takes the displayed global demand and weight inequalities as hypotheses.

There is no Lean construction of a Book from a Moore graph. Sections 2–6 and 11–20 explain the graph interpretations, reciprocal directions, normalization, lane arithmetic and transfers. The derivation of the earlier weighted inequalities is in Study 887. Lean does not verify either Python generator or a general graph-to-table equivalence.

## Checking the finite inputs

[Grid search](orders.py) · [Clique counts](orders.log) · [Seed verifier](repair.py) · [Deletion log](repair.log) · [Seeds](seed.txt) · [Charges](charges.json)

The grid search starts with the 36 fixed edges. It tests all candidate edges separately and in pairs. Ignoring higher-order conflicts is a relaxation. It regenerates the root declarations in the Lean source. A second pass enumerates unnormalized cliques, computes blocked sites with sets and obtains minima 5, 9 and 18 at sizes 3, 4 and 5. The cross-check script independently tests the edges, pair conflicts and both signature lists, and checks the normalization of each node.

The seed file is unchanged from Study 887. The verifier takes translates 0 through 23 of each of the 34 lines. The original ID is 25 times the zero-based line index plus the translate. Each entry in charges.json is a pair of an event price and a sparse list of ID and charge pairs. Events are ordered as in repair.log. Integer weights were found by linear programming and scaled by 72. Checking needs no optimizer or floating-point tolerance. Each option encodes one or two IDs as 1024i+j with j=850 marking a missing second ID. The fee at ID i is byte i of the event table, counting from the low end. The verifier rebuilds the exact Lean event declarations from the original seeds and prices.

## Reproduction

Use the Lean 4.19.0 release (Linux x86_64 commit 6caaee842e94), Python 3.12.16, a POSIX shell and sha256sum. Download the archive and its adjacent digest.

```sh
sha256sum -c proof.zip.sha256
python3 -m zipfile -e proof.zip replay888
cd replay888
sh replay.sh
PAGES=1 sh replay.sh
```

[replay.sh](replay.sh) checks [SHA256SUMS](SHA256SUMS), recompiles and rechecks the data in an empty temporary directory and compares four logs byte for byte. The axiom audit permits only propext, Classical.choice and Quot.sound. Normal replay requires no network or Mathlib. The optional last command also regenerates both PDFs via [render.py](render.py) and compares 48 RGB page digests at 144 dpi with [visual.log](visual.log). This uses PyMuPDF 1.26.6, fonttools 4.61.1, DejaVu Sans, Sans Bold and Sans Mono and PyMuPDF's bundled Chinese font. Set DEJAVU to the font directory if required. Other fonts or releases may change the pixel digests.
