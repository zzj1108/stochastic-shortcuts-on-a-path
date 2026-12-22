# 596　A reverse test from two integral eigenvectors

Zijia Zhang　·　2026-12-23　·　Working paper, not peer reviewed. Directed by the author with research, proof and writing assistance from ChatGPT.

### Recovering the positive component

Use the monochromatic, far and rim indicators B, F and R of study 594. Write v=3w−2F with Av=−8v. Starting from AB=7B+5F+5w+10R, an appropriate multiple of v cancels the w contribution.

> **Set Y=27B+3v−5F. Then AY=7Y and Y is orthogonal to v. Conversely a pair of eigenvectors satisfying this integer relation recovers the adjacency count for B.**

    AY = 27AB − 24v − 5(52F+54R)

The rim terms 270R and −270R cancel. Substitution of 3w=v+2F leaves 189B+21v−35F. Symmetry of A also gives 7⟨v,Y⟩=−8⟨v,Y⟩.

On the far set v≡1 modulo three, so Y≡−2 modulo nine. Both vectors vanish on the rim and core.

## Testing adjacency from spectral data

### Divisibility and binary values

Given AF=52F+54R and integer eigenvectors v and Y at −8 and 7 respectively, first check divisibility of v−F by three. Then compute

    w = (v+2F)/3 ,      B = (Y−3v+5F)/27 .

The second numerator must lie in {0,27}, and the recovered B must vanish outside the far set. If these tests pass, applying adjacency gives

    27AB = 189B + 45v + 225F + 270R .

Division by 27 and elimination of v yield exactly the degree formula of study 594. This reverse implication uses just three vector equations and divisibility. It does not supply the matching of colours across five blocks.

### Verification

In P596.lean, seven, orthogonal and decode verify the forward conclusions. The theorem inverse derives adjacency from abstract vector equations. Binarity is an additional screen when using the inverse.
