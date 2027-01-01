# Study 890 · Incidence trees and rectangles with 42 or more partners

[入口 · Overview](../../papers/890.md) · [中文](ZH.md) · [English](EN.md) · [中文 PDF](ZH.pdf) · [English PDF](EN.pdf) · [Reproduction archive](proof.zip) · [Digest](proof.zip.sha256)

## Results

This working paper concerns a hypothetical degree-57 diameter-two Moore graph with no Petersen copy. The six classes of based rectangles and the global inputs are from [Study 887](../887/README.md). Partners have the same base, share a cell and differ in both support sets.

* The ceiling on the partner count drops from [874](../889/README.md) to **873**, without long-position or claw-period hypotheses.
* If the weighted area D is at least 28 times the number of based cells, at least **203,844** rectangles have at least 41 partners, of which at least **79,803** have at least 42. The earlier pentagon minimum and period-at-most-six hypotheses suffice for this input. The improvement comes mainly from new integer coefficients. Keeping the earlier weights and changing the ceiling alone would give 22,602.
* Under the correction inequality of Study 887, K at most 545,432,289 forces at least one rectangle with 42 or more partners. At minimum pentagon long count, R at most 34,089,518 suffices. No positive global Petersen lower bound or optimality of 873 is claimed.

## Proof and verification map

[Lean](P890.lean) · [Axiom report](build.log) · [Grid](grid.py) · [Small trees](parts.py) · [Enumeration](audit.py) · [Enumeration log](audit.log) · [Second checks](check.py) · [Check log](check.log)

The 34 Lean theorems verify the finite and arithmetic statements specified below. The proof from graph hypotheses also uses mathematical arguments and Python generation. In particular, a successful compilation alone does not certify the graph-to-table reduction.

1. Sections 2–7 use the grid of Studies 887–889. The cell bound uses Study 887 §5. The two readings imply conservation for each colour at recorded sites. Test.oneGap is the sum cancellation for one unrecorded site. Test.threeColours and fourFail derive the four-record obstruction directly from the matching equations and a two-label budget. The eleven known arcs are separately partitioned into colour classes in check.py.
2. Sections 8–13. Count.component and sumBound prove the gain estimate from connectivity and capacity in Piece. Count.ten uses the singleton tally in Book. The leaf count, size thresholds, pruning inequalities and terminal arithmetic are checked separately. The geometric meaning of these counts and the generation of the small tree shapes are supplied in the text. All extendible qualifying prefixes are retained.
3. Sections 14–17. Each Board stores the number of sites and trees left, minimal necessary subset masks, viable one-axis label indices, surviving six-site masks when needed and known sites of record 19. Bit x represents cell x. Test.boardsOK checks all 156 rows, including multiplicities. Test.closeBoard rules out a completion satisfying the stated Reach obligations. The proof that actual completions supply these obligations uses the leaf and terminal arguments and the Python corner tests. The labels in a Board are recorded with multiplicity, independently of source coordinates.
4. The cycle masks use bit 6i+j for arc i to j. Test.denySound verifies a negative result for recursive removal of contained cycles. Test.cycleCheck checks three row obstructions up to symmetry and the additional closed mask in §17. Python computes the list of 28 simple cycles. The direct four-record proof does not need the virtual closing arc.
5. Count.ceiling and allTypes take a Profile as a hypothesis. This is the finite reduction of a putative ten-tree choice to a decomposable rejected line or a reachable suffix. The Python enumeration and manuscript supply this step. Count.many is the comparison using the previous global prices.
6. Sections 18–23. Price.tables, rates and lines check both sets of integer inequalities, all axis sizes, orientations and cell multiplicities. Ledger.master proves the aggregate inequality for lists of cells, meetings and rectangles satisfying Data. The incidence regroupings, charge capacity and type degree bounds are inputs. Ledger.populations and robust use the stated weighted-area or correction inequality. Earlier pentagon and claw counts are external mathematical inputs. The solver used to find coefficients is unnecessary for verification.
7. The second program checks local edges by common-neighbour sets, regenerates placements by support, enumerates rooted selections in a different order, checks the symmetry action, reconstructs free arcs from edges and tests all abstract small-tree incidence profiles. It checks the two price systems with exact fractions. It shares the record compatibility predicates and does not independently repeat the full large-tree search.

## Reproduction

Use the Lean 4.19.0 release (Linux x86_64 commit 6caaee842e94), Python 3.12.16, a POSIX shell and sha256sum. Download the archive and its adjacent digest.

```sh
sha256sum -c proof.zip.sha256
python3 -m zipfile -e proof.zip replay890
cd replay890
sh replay.sh
PAGES=1 sh replay.sh
```

[replay.sh](replay.sh) checks [SHA256SUMS](SHA256SUMS), recompiles and rechecks the data in an empty temporary directory and compares three logs byte for byte. The axiom audit permits only propext, Classical.choice and Quot.sound. Normal replay requires no network or Mathlib. The optional last command also regenerates both PDFs via [render.py](render.py) and compares 48 RGB page digests at 144 dpi with [visual.log](visual.log). This uses PyMuPDF 1.26.6, fonttools 4.61.1, DejaVu Sans, Sans Bold and Sans Mono and PyMuPDF's bundled Chinese font. Set DEJAVU to the font directory if required. Other fonts or releases may change the pixel digests.
