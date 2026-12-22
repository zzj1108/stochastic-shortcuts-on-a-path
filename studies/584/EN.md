# 584　Only one opposite pair survives at ninety

Zijia Zhang　·　2026-12-23　·　Working paper, not peer reviewed. Directed by the author with research, proof and writing assistance from ChatGPT.

### A second test at equality

Let A be adjacency in a hypothetical degree-57 Moore graph, with Ad≡2d modulo five and exactly 90 supported vertices modulo five. Study 582 makes each component constant, still allowing different labels on separate components.

> **All labels can be simultaneously normalized to 0, 1 and −1. Each sign occupies 45 vertices and induces at most nine cycles.**

Let h count vertices carrying ±2 and let T record their signs, zero elsewhere. Multiplication by two swaps the opposite pairs while preserving both the equation and the support. We may first work with h≤45.

### How small can an occupied class be?

If h>0 take such a point x with σ=T(x). Study 582 gives ΣT=0 and σAT(x)=2. The vector v=T²+σT takes value two exactly on vertices of the same class and sign.

## The small class violates a quadratic bound

By looplessness and nonnegative adjacency, x and its neighbours contribute at least six to the sum of v.

    h = Σv ≥ v(x)+Av(x) ≥ 2+2σAT(x) = 6

No cycle length estimate is needed. Girth at least five together with balance would even give h≥10, but six suffices to eliminate the smaller pair.

### The frequency gap finishes the argument

At s=90 study 583 requires h(52−h)≤180. On the interval from 6 to 45 the minimum of this concave quadratic is 276, a contradiction. The smaller pair must be empty.

Balance splits the remaining pair into two sets of 45 vertices. Each vertex has two neighbours of its sign and each cycle has length at least five. These are necessary conditions for equality.

### Verification

P584.lean checks scaling, the six-point bound and the dichotomy h=0 or 90 in rotate, turn, multi and pure90. The cycle count follows in the text.
