# 590　A fifteen-point gap in the presence of a full column

Zijia Zhang　·　2026-12-23　·　Working paper, not peer reviewed. Directed by the author with research, proof and writing assistance from ChatGPT.

### Ruling out two deficient columns

Use the balanced colour-preserving pentagon of study 587. Write δᵢ for the deficit in the monochromatic count relative to 110 and D=Σδᵢ. A full column has δᵢ=0.

> **With one full column, D is either zero or at least 15. In particular for D≤14 every mixed point has exactly one neighbour of each rim colour.**

Suppose exactly two columns are deficient and D≤14. Subtract a full column from a deficient one to obtain d. Write s for its modular support size and h for its number of ±2 labels. Studies 587 and 589 give

    90 ≤ s = 5D+2h ≤ 7D ≤ 98 .

Thus 10≤h≤14. Study 583 requires h≤6 or h≥30. This contradiction shows that the two-column case itself requires a deficit of at least fifteen.

## Why one full column suffices

### Counting deficient columns

Now assume only one known full column and D≤14. By study 588 each positive deficit is at least five. There can be at most two deficient columns, and the previous page eliminates two.

Four full columns agree in a binary column t. If t=0 on a mixed row, the remaining entry must be five, contradicting the definition of a mixed row. Thus t=1 there and the last entry is one too. The column sum formula makes its deficit zero as well.

### Scope of the argument

At D=15 the column count allows three deficits of five. Even with only two deficient columns, s can reach 105 under the row bound, outside the range of the gap at 98.

### Verification

The lemmas gap, twoFloor, few5 and anchor in P590.lean pass from Loose to Painted. Block sizes then follow from sizes in volume XIII.
