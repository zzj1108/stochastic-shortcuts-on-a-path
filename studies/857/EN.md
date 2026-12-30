# Repeated routes and Petersen subgraphs

*A 65-cell bound at every edge and five balanced labellings*

Zijia Zhang  ·  2026-12-30  ·  Working paper, not peer reviewed

Research, writing and formalization assisted by ChatGPT.

Suppose a simple strongly regular graph with parameters (3250,57,0,1) exists. Each base edge gives a 56 by 56 grid. Move each internal edge to the other diagonal of its rectangle and route the resulting pair along a shortest path in the original graph.

## Main result

If the base edge lies in no Petersen copy, at least 65 distinct cells each have two such routes sharing their first step. Every cell has a neighbour of this kind. Counting each use of a first step after its first use gives at least 1,568 repetitions.

```
4p + U ≥ 65,                    2p + E ≥ 1568.
```

Here p counts copies through the base edge, U counts starts with a repetition and E counts repetitions with multiplicity. Under five new labellings, any two row matchings involved in a repetition are simultaneously mixed on at least three labellings.

The inequalities allow p to vanish. They constrain the local structure in that case. Positivity of the global count remains open.

# 1  The grid of a base edge

Take an edge zt. Its endpoints have neighbour sets I and B after the opposite endpoint is removed. Adjacent vertices have no common neighbour, and distinct nonadjacent vertices have exactly one. Thus triangles and quadrangles are absent. A row label i in I and a column label a in B are nonadjacent. Write (i,a) for their unique common neighbour.

```
2 + 56 + 56 + 56² = 3250.
```

The cells lie outside both endpoint neighbourhoods. Two different coordinates for a cell would give a second common neighbour to two row or two column labels. The vertex count leaves nothing over. Each cell has precisely its two coordinate labels as external neighbours.

## Internal adjacency H

Each cell has 55 internal neighbours. Cells sharing a row already have a common neighbour and hence are nonadjacent with no common cell neighbour. The same holds for columns. The 55 neighbours use each other row and column once. Edges from row i to row j give a fixed-point-free permutation Pij with inverse Pji.

# 2  Exchanging the diagonals

Write H(x,y) for the internal adjacency indicator. A second symmetric zero-one matrix K reads the adjacency after the column coordinates have been exchanged.

```
x = (i,a),     y = (j,b),     K(x,y) = H((i,b),(j,a)).
```

Each x has 55 neighbours under K as well. For each j distinct from i the unique choice is b=Pji(a). Reusing b for two different rows would give the cell (i,b) two neighbours in column a. The choice b=a is impossible.

## Direct and indirect routes

When K(x,y)=1 and H(x,y)=1, both diagonals are edges. Call this a direct route. Otherwise the unique common neighbour w of x and y lies inside the grid since x and y share neither coordinate. For the chosen start x assign this route to its first step xw.

```
K(x,y)=1  ⇒  H(x,y) + Σw H(x,w)H(w,y) = 1.
```

Interchanging z and t transposes the grid and preserves K because H is symmetric. We use one orientation per base edge throughout.

# 3  Normalizing direct routes

Fix a rectangle with both diagonals present. Take the base endpoints, two row labels, two column labels and four cells. The displayed edges give each vertex three neighbours. Starting at z there are three vertices in the first layer and six in the second. Those six have internal degree two and form a hexagon by the girth condition.

The two neighbours of each first-layer vertex on the hexagon must be opposite. This gives the Petersen graph. Its diameter is two, so an extra edge would make a triangle. Conversely a copy through the base edge selects two row and two column labels. Diameter two forces all four cells, and the remaining degrees force both diagonals.

## Two orientation conventions

Each of the two edges of a double rectangle contributes two directed routes. Let d(x) count direct routes starting at x. Count global copies P by vertex set. Each has 15 possible base edges.

```
d(x) = Σy H(x,y)K(x,y),        Σx d(x) = 4p.
Σe p(e) = 15P,                   Σe Σx d(x) = 60P.
```

Study 856 chose one reading per unordered row pair. Here both row directions are used, doubling its coefficient.

# 4  Repetitions and vacancies

At each cell x there are 55 possible first steps. For a neighbour w let ℓ(w,x) count the targets among the 55 K-neighbours of x reached via w. Direct targets do not use a two-step slot.

```
ℓ(w,x) = Σy H(w,y)K(x,y),     Σ(w∼x) ℓ(w,x) = 55 − d(x).
```

Let v(x) count unused first steps. For each used first step, add all routes beyond the first to e(x). Three routes sharing one step contribute two repetitions.

```
v(x) = Σ(w∼x) [ℓ(w,x)=0],    e(x) = Σ(w∼x) max(ℓ(w,x)−1,0).
v(x) = d(x) + e(x).                                           (1)
```

Subtracting the number of used positions from 55 gives the second line. Let S consist of cells with a vacancy. We distinguish the number U of starts with a repetition from the total excess E. A cell can have both a direct route and a repetition.

```
S = {x : v(x)>0},         U = Σx [e(x)>0],         E = Σx e(x).
```

# 5  A handshake in each neighbourhood

Fix w and restrict the edges of K to the 55 neighbours of w in H. In the resulting simple graph F(w) the degree of x is exactly ℓ(w,x).

```
Σ(x∼w) ℓ(w,x) = 2 × number of edges of F(w).
```

If all degrees were one the left side would be 55, which is odd. Thus w has some neighbour x with ℓ(w,x) different from one. Zero gives a vacancy directly. A degree of at least two gives a vacancy by (1).

## A total dominating set

It follows that every cell has an H-neighbour in S, including every cell of S itself. This is precisely total domination. In particular when p=0 all direct counts vanish and S is exactly the set of starts with a repetition.

When the witness at w has ℓ(w,x)=0, a repetition must occur at a different first step from x unless x has a direct route. The covering statement requires only that x be adjacent to w.

# 6  Multiplicities and equality

For each w the sum of absolute deviations of the degrees from one is a positive odd integer. Reverse the order of summation and separate the contributions at zero and above one for each start.

```
Δ(w) = Σ(x∼w) abs(ℓ(w,x) − 1) ≥ 1.
3136 ≤ Σw Δ(w) = Σx (v(x)+e(x)) = 4p + 2E.                 (2)
```

Equality in (2) requires a single exceptional vertex in each F(w). An isolated exception leaves a matching of 27 edges. An exception of degree two has two neighbours of degree one and leaves 26 independent edges on the other 52 vertices. Conversely those alternatives imply equality.

## Exact counts of the two types

Let n₀ and n₂ count neighbourhoods of these two types. Counting the exceptions and using (1) gives

```
n₀ + n₂ = 3136,     n₀ − n₂ = 4p,     n₂ = 1568 − 2p.
```

In the copy-free equality case the two types split evenly. At each start the two exceptional counts also agree, so no start carries more than 27 repetitions.

# 7  Equations for distinct starts

To bound U we must prevent concentration on too few cells. Using only H, we prove that every total dominating set has at least 65 cells. Let f be the indicator of such a set, with size s. Use H also for summation over neighbours. Let R and B sum along an entire row or column respectively, including the cell itself.

```
t = Hf ≥ 1,        r = Rf,        c = Bf.
Ht + t + r + c = 56f + s,       Rt + r = Bt + c = Hr + r = s.    (3)
```

For the first equation count two-step walks. There are 55 returns at a cell. A target in a different row and column is reached once, either directly or in two steps. Other targets sharing a coordinate are reached neither way. Hence H²+H+R+B has diagonal 57 and off-diagonal entries one.

The remaining equations follow from one neighbour in every other row and column. The neighbours of any cell meet at most as many occupied columns as a full row does. A column is occupied if it contains a selected cell.

# 8  The case of nine selected neighbours

Suppose s≤64. The row sum Rt has 55 other terms besides the one under consideration, each at least one. The same holds in a column. Hence

```
t(x) + r(x) ≤ s−55 ≤ 9,             t(x) + c(x) ≤ 9.               (4)
```

In particular r and c are at most eight. At an unselected x, Ht is at least 55 in (3), so t(x)+r(x)+c(x)≤9. Separating the contribution of a known neighbour w gives a stronger inequality.

```
f(x)=0,  w∼x   ⇒   t(w)+t(x)+r(x)+c(x) ≤ s−54 ≤ 10.           (5)
```

## Suppose t(w)=9

By (4), s=64 and the row and column of w are empty. Its nine selected neighbours occupy nine distinct columns. By (5), every unselected neighbour lies in an empty row and an empty column.

If a row contained eight selected cells, every unselected cell in it would lie in an empty column, since its t is at least one and its row sum already eight. This would leave only eight occupied columns, a contradiction. All row sums are therefore at most seven.

# 9  Lowering nine to eight

Continue with t(w)=9. Sum the row sizes at all 55 neighbours of w. Each other row occurs once and the row of w is empty. On the other hand, unselected neighbours are in empty rows, and the remaining nine terms are at most seven each.

```
64 = s − r(w) = Hr(w) ≤ 9 × 7 = 63.
```

Consequently t never exceeds eight. An average alone would not exclude nine. The argument uses distinct columns, the two-step constraint at unselected cells and coverage of the remaining rows.

## A second count on selected cells

On a selected cell x we have t(x)+r(x)≤9 by (4) and c(x)≤8. Thus (3) gives Ht(x)≥s+39. Symmetry allows H to move to the other factor of a finite sum.

```
Σx t(x)² = Σx f(x)Ht(x) ≥ s(s+39).                            (6)
```

Edges within the selected set are allowed. Each selected cell itself must be dominated by another selected cell.

# 10  The second moment and divisibility

For 1≤t≤8 we have (t−1)(8−t)≥0. Each selected cell has 55 neighbours. Combine the resulting upper bound with (6).

```
s(s+39) ≤ Σx t(x)² ≤ 9 × 55s − 8 × 3136.
(s−64)(s−392) ≤ 0.
```

Under s≤64 only s=64 remains. Both endpoints are then 6,592, so every t is either one or eight. Each t−1 is a multiple of seven, yet their sum is

```
55 × 64 − 3136 = 384 = 7 × 54 + 6.
```

This proves the lower bound 65 on total domination. Attainability at 65 is not established.

## The remainder in Lean

The formal proof incorporates the equality case into a pointwise inequality checked on the eight possible values. The sum of residues is at least the residue of the sum since carrying only decreases the latter.

```
t² + 8 + ((t−1) mod 7) ≤ 9t.
```

At s=64 this removes at least six from the second moment upper bound.

# 11  Two ways to bound the copy count

Return to S from Section 4. By (1), each member has a direct route or a repetition. A cell with both is needed only once. Sections 5–10 give

```
65 ≤ size(S) ≤ Σx [d(x)>0] + U ≤ 4p + U.
1568 ≤ 2p + E.
```

The first bound is sensitive to concentrated repetitions. The second is stronger when each repeated start has little excess. Either can be applied independently. To compute U and E, list two-step routes by start and group them by first step. No catalogue of copies is needed.

## Global sums

Sum over the 92,625 unoriented edges. Write UG and EG for the sums of U and E. The same vertex in two different grids gives separate records.

```
60P + UG ≥ 6,020,625,              30P + EG ≥ 145,236,000.      (7)
```

If P=0 every grid satisfies both local bounds and its repeated starts totally dominate the grid. Conversely a single edge with U≤64 or E≤1,567 forces a copy through that edge.

# 12  From a start to two row matchings

Take a repeated start x=(i,a). There is a first step xw shared by routes to distinct targets y=(j,b) and y′=(k,c), both K-neighbours of x adjacent to w. The row and column properties of K give three distinct row indices and three distinct column indices.

```
Pji(a)=b,        Pki(a)=c,        Pji(b)≠a,        Pki(c)≠a.      (8)
```

The last two statements follow from the absence of triangles. If Pji(b)=a then y is adjacent to x despite their common neighbour w. The direction is from j towards i and the same permutation of column labels is applied twice.

## Testing the shared step using permutations

If w=(h,d), its row differs from i,j,k. Writing out the three adjacencies gives a test entirely in terms of row permutations.

```
d = Pih(a),      Phj(d) = Pji(a),      Phk(d) = Pki(a).
```

For fixed i,a,h count the rows j satisfying the first target equality. The result is ℓ(w,x). A repetition requires two distinct target rows to satisfy the equality together.

# 13  Constructing the five labellings

Identify the 56 columns by any bijection with the following polynomials over the field of seven elements. There are six families of degree at most one and two quadratic families. In each family A ranges over the entire field.

```
A + B T                 B = 0,1,2,3,4,5.
A(1+T) + C T²           C = 1,2.
```

Evaluation at t=0,1,2,3,4 gives five labellings bₜ. Each family in the first line gives all seven values. The same holds in the second line since 1+t is nonzero. Thus every label occurs eight times in each labelling.

## Two separation properties

The difference of distinct columns is a nonzero polynomial of degree at most two. Hence two columns agree on at most two labellings. This detects transpositions. We will also show that the joint support of every two labellings admits no nonzero translation. That property will ensure simultaneous mixing.

Compared with Study 856 the quadratic part has two families and its linear coefficient varies with A. This makes the two directions of lines intersect.

# 14  Two labellings cannot both be pure

For distinct t and u consider the ordered value pairs of all columns. The six low-degree families give distinct parallel lines in direction (1,1), since the difference of evaluations is B(u−t). The lines cover 42 points, leaving one parallel line unused.

The quadratic families give two lines of direction (1+t,1+u), possibly coincident. Each meets the unused line once since their directions are not parallel. Thus the joint support has either 43 or 44 points.

## Ruling out constant increments

If a permutation has constant increments on both labellings, those increments translate the joint support onto itself. A nonzero translation has orbits of length seven, which divides neither 43 nor 44. Both increments must be zero.

Among at least 43 value pairs from 56 columns some pair occurs only once. The zero translation fixes that column. A fixed-point-free permutation can therefore be pure on at most one labelling. It is mixed on at least four, and any two such matchings are both mixed on at least three.

# 15  Detecting a return in two steps

For a fixed-point-free permutation Q and a column a, write b=Q(a) and c=Q(b). A labelling votes if the first step changes the label and the second step restores it.

```
V(a,b,c) = Σ(t=0,…,4) [bₜ(a)≠bₜ(b) and bₜ(a)=bₜ(c)].
V(a,b,c) ≥ 3    ⇔    c = a.                                 (9)
```

If c differs from a, the first and last labels agree at most twice by Section 13. If c equals a they always agree, while a and b differ on at least three labellings. Every vote is on a mixed labelling since a constant increment h would need to be nonzero with 2h=0.

## The local alternative

Every w has a neighbour x in S. If x has a direct target there is a reading with at least three votes. Otherwise (1) supplies two targets sharing a first step. Section 14 guarantees at least three common mixed labellings for their matchings, yet (8) and (9) limit each reading to two votes.

At least 65 distinct x satisfy this alternative. Simultaneous mixing is compatible with the absence of returns.

# 16  Why mixing alone does not suffice

Number the columns from 0 to 55. Take the six low-degree families in the order of Section 13 followed by the two quadratic families, with A increasing from zero in each. Consider the following single long cycle, written in cyclic order.

```
Q = (1, 0, 2, 3, 4, …, 54, 55).
```

On the first family B=0 all five labellings equal A. The increment from 1 to 0 is −1 and from 0 to 2 is 2, so all five are mixed. Yet this permutation has no transposition. It tests the logic for a single matching and is not asserted to extend to a grid.

## Checking the five labellings

Of the 1,540 unordered column pairs, 694, 712 and 134 agree in zero, one and two positions respectively. Counting all 172,480 triples with a distinct from b and arbitrary c gives the following vote counts. Each reading has two steps and three column values.

```
c ≠ a       V=0       86,648       V=1       71,424       V=2       11,328
c = a       V=3            268       V=4         1,424       V=5         1,388
```

The domain includes inputs such as b=c that do not come from a fixed-point-free permutation. The test remains valid on this larger domain.

# 17  Small graphs and auxiliary tests

The independent program reconstructs the grid at every unoriented edge from adjacency lists. The degree-three example joins disjoint two-subsets of a five-set. The degree-seven example has two groups of 25 vertices denoted L(i,j) and R(k,l), with indices modulo five.

```
L(i,j) ∼ L(i,j+1),      R(k,l) ∼ R(k,l+2),      L(i,j) ∼ R(k,ik+j).
```

First verify common-neighbour counts for every pair. For each rectangle directly test whether the induced graph on its ten vertices is cubic and compare with the double-diagonal test. Deduplication by vertex set gives 1 and 525 Petersen copies.

```
degree 3       15 edges             Σd = 60
degree 7     175 edges             Σd = 31,500
```

Both small graphs have K=H and cannot test the repetition branch. In the first degree-seven grid we therefore hold H fixed and relabel only K by all 720 column permutations. The conditions for the handshake and routing persist, while the true flip relation is no longer required.

In 144 cases the direct, excess, repeated-start and vacancy-start counts are 20, 55, 25 and 30. These tests do not imply existence in degree 57.

# 18  Scope of formal verification

P857.lean uses Std in Lean 4.19.0. Each of 49 theorems has an axiom report. Finite sums are defined on lists. No external computation is accepted as a proof.

## Grid and counts

Grid records symmetry, binary entries, line actions, the projection inequality and the two-step equation. Grid.domination derives the domination bound. Cross takes a symmetric hollow relation of row sum 55 avoiding the given row and column. Cross.covers and the two charge theorems prove coverage and both counts.

Record.globalBounds takes 92,625 records and the identity that the direct total equals 60P and derives (7). Sections 1–3 and 7 give the paper proofs constructing the grid from the host, verifying these inputs and establishing the ten-vertex correspondence.

## Labellings and readings

Panels checks a witness column for each of 49 shifts on each of ten pairs of labellings. It also verifies balance, separation, common mixing and the vote test. Readout takes a duplicate-free cell list, binary K, fixed-point-freeness and the equivalence between square return and direct adjacency. Its dichotomy and everywhere theorems give Section 15's local alternative.

# 19  The remaining quantity to control

Given an actual grid, for each start (i,a) and each h different from i, compute the following count. Each test uses three matching evaluations. The restrictions exclude the original and intermediate rows as target rows.

```
L(i,a,h) = Σ(j≠i,h) [Phj(Pih(a)) = Pji(a)].
U = Σ(i,a) [max(h≠i) L(i,a,h) ≥ 2].
E = Σ(i,a) Σ(h≠i) max(L(i,a,h)−1,0).
```

None of these counts requires filtering for transpositions. One approach to positivity is to bound simultaneous target equalities at some base edge. Another is to bound the sum of U or E strictly below the corresponding constant in (7).

## What remains open

The domination proof allows a general K. The actual K and H come from a single adjacency table and must also be compatible across base edges. The required upper bound has not been derived from this compatibility. Zero copies and the existence question in degree 57 remain unresolved.

## Related studies in this series

Study 402 gives the double-rectangle correspondence. Study 856 gives the original five labellings and the per-start test. Here we give a different joint support construction and lower bounds on route repetitions.
