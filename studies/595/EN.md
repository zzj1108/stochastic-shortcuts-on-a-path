# 595　An integral eigenvector at minus eight

Zijia Zhang　·　2026-12-23　·　Working paper, not peer reviewed. Directed by the author with research, proof and writing assistance from ChatGPT.

### Fixed sums on rim neighbourhoods

For the saturated pentagon of study 594 let B, F and R indicate monochromatic, far and rim vertices. On a monochromatic vertex w counts neighbours in its own block. At a rainbow vertex it counts neighbours in any one block minus one. Elsewhere w is zero.

> **At each rim vertex the w values on its 54 far neighbours sum to exactly 36. The integral vector v=3w−2F has eigenvalue −8 on the entire graph and is supported precisely on the far set.**

Study 594 gives AB=7B+5F+5w+10R. Sum using |B|=550, |F|=2970 and |R|=275 to obtain

    5Σw = 50·550 − 5·2970 − 10·275 = 9900 .

Hence Σw=1980. The far average of two thirds is reproduced in every rim neighbourhood.

## Eliminating the block indicator

### From a quadratic relation to a linear one

Substitution into A²B+AB=56B+550 gives

    8AB + 5AF + 5Aw + 10AR = 56B + 550 .

Use AF=52F+54R and AR=50C−3R+5, with C+R+F=1 eliminating C. The terms 56B cancel to give

    Aw = 40F − 8w + 36R .

This gives 36 on the rim. Moreover 3Aw−2AF=16F−24w=−8v, with the rim terms cancelling too.

### Why the support has no holes

At far points v≡1 modulo three, precluding zero. Elsewhere F=w=0. The sum of v seen by each rim point vanishes, so an eigenvector found on the far graph alone must also pass these 275 boundary equations.

### Verification

P595.lean proves the sums, adjacency and eigenvalue equations, rim constraint and residue conditions.
