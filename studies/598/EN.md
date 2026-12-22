# 598　Local restrictions at high internal density

Zijia Zhang　·　2026-12-23　·　Working paper, not peer reviewed. Directed by the author with research, proof and writing assistance from ChatGPT.

### A large value also costs its neighbourhood

In a saturated pentagon let E count directed internal edges of one monochromatic block. Let w count neighbours in the same block on monochromatic vertices, neighbours in any one block minus one on rainbow vertices, and zero elsewhere. Study 597 gives Σw(w−1)=440−15E.

> **At every far vertex the value t=w(x) satisfies t²+15t+15E≤520. At the allowed maximum E=28 we have w≤5 everywhere. If five occurs, every other value is zero or one.**

Write c(y)=w(y)(w(y)−1). Every integer m satisfies both m(m−1)≥0 and m(m−1)≥−2m, the second being equivalent to m(m+1)≥0.

Keep the exact cost at x, use the second inequality on its neighbours and nonnegativity elsewhere. Looplessness makes these parts disjoint.

## Neighbourhoods near the extreme

### A negative sum incurs a cost

By study 595, Aw(x)=40−8t at a far point. Thus

    440−15E ≥ t(t−1) − 2(40−8t) = t²+15t−80 .

For example t=6 requires cost at least 46 and hence E≤26. For t=7 the minimum cost is 74 and evenness gives E≤24.

### If E=28 and five occurs

The total cost is 20, consumed entirely by one five. Elsewhere w(w−1)=0. As Σw=1980 there are exactly 1975 ones. At the centre Aw=0 and all neighbours have nonnegative values, so every neighbour has value zero.

A rim point seeing the five must see 31 ones among its other far neighbours. Any other rim point sees 36 ones. This leaves two rim row types to test.

### Verification

P598.lean checks the bound and extremal value restrictions. Neighbour and rim counts follow in the text.
