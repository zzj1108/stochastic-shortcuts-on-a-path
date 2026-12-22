# 597　Internal edges determine both spectral norms

Zijia Zhang　·　2026-12-23　·　Working paper, not peer reviewed. Directed by the author with research, proof and writing assistance from ChatGPT.

### Reusing the integer cost

At the saturated endpoint of study 593 let E be the directed internal edge count of any monochromatic block. Studies 595 and 596 construct v=3w−2F and Y=27B+3v−5F from the monochromatic and far indicators B and F.

> **Either squared spectral norm uniquely determines E. The norms vary in opposite directions and have a constant weighted sum.**

    ‖v‖² = 9900 − 135E ,    ‖Y‖² = 237600 + 1215E

    ‖Y‖² + 9‖v‖² = 326700

At a monochromatic vertex w counts neighbours of its own block. At a rainbow vertex it counts neighbours per block minus one. Elsewhere w vanishes. Thus the four cost cases in volume XIII all equal w(w−1).

    Σw(w−1) = 440−15E ,     Σw = 1980 .

## Two energy calculations

### The negative component first

Since wF=w and F²=F, pointwise v²=9w(w−1)−3w+4F. Insert |F|=2970 and the two sums on the previous page to obtain the first identity.

### Using orthogonality

From Y−3v=27B−5F and BF=B expand the square on the right. The cross term on the left sums to zero by distinct eigenvalues.

    ‖27B−5F‖² = 459·550 + 25·2970 = 326700 .

Subtracting 9‖v‖² gives the second formula. Since E is even from 0 to 28, the permitted squared norms of v run from 9900 down to 6120 in steps of 270, at most fifteen candidates.

These lengths are necessary. Realizability by vectors satisfying all combinatorial conditions remains open.

### Verification

P597.lean verifies the unified cost, both norm formulas and the constant weighted sum.
