# Mixed matchings and two-cycle detection

*A 136-pair bound and five tests for Petersen copies*

Zijia Zhang  ·  2026-12-30  ·  Working paper, not peer reviewed

Research, writing and formalization assisted by ChatGPT.

Suppose a simple strongly regular graph has parameters (3250,57,0,1). At a directed edge zt label the columns of its 56 by 56 grid with seven residues in equal numbers. Call a pair of rows mixed when the label increment across its perfect matching varies with the input.

## Theorem 1    A bound for every labelling

For every directed edge and every such labelling at least 136 of the 1540 pairs are mixed. The bound of 128 in Study 855 cannot be attained. The key restriction is that two vertices of mixed degree four joined by a nonzero constant shift must share at least two mixed neighbours.

## Theorem 2    Detection in five readings

Choose the five balanced labellings specified below. For one matching and one input, apply the permutation twice. Set Hₜ(a)=1 if the first step changes colour and the second returns to the starting colour, and zero otherwise. Only mixed matchings can score.

```
Σ(t=0,…,4) Hₜ(a) ≥ 3     ⇔     Pij²(a) = a.
```

Choose one orientation per host edge and count each unordered row pair once. The number of qualifying starts is exactly 30 times the number of Petersen copies. Positivity of this total remains open here.

# 1  From an edge to a matching family

The parameters give degree 57, no common neighbour for an adjacent pair, and one for a distinct nonadjacent pair. As in Studies 401 and 855, use row and column sets

```
I = N(z) ∖ {t},              X = N(t) ∖ {z}.
```

Each i in I is nonadjacent to each a in X, since an edge would give a quadrangle. Write (i,a) for their common neighbour. The absence of triangles and quadrangles places these cells outside both endpoint neighbourhoods and makes their coordinates unique. The count 2+112+3136=3250 exhausts the graph.

Each cell has 55 neighbours inside the grid, one in each other row and each other column. Let Pij send a column of row i to the adjacent column of row j.

```
Pji = Pij⁻¹,       Pii = id,       Pij(a) ≠ a   (i ≠ j).
```

## The host condition used here

Fix i distinct from j and a column a. The direct route from (i,a) to j and routes via a third row have 55 distinct endpoints, missing only column a. A collision gives a triangle or quadrangle. Cells in a column already share its column vertex. Use k=j for the direct route.

```
{ Pkj(Pik(a)) : k ≠ i } = X ∖ {a}.                      (1)
```

# 2  Inputs and notation

Let b map X to residues modulo seven with eight preimages each. Constant displacement defines a pure matching with shift hij. The other matchings form a graph G on the rows, with neighbourhoods Dᵢ. Reversing a matching negates the increments and reorders the inputs.

```
dij(a) = b(Pij(a)) − b(a),       Dᵢ = {j : dij varies}.
```

For each i,a the 56 increments dij(a) use each residue eight times. Delete the pure entries including the identity to obtain a residual multiset Rᵢ independent of a. Fixing the output also gives Rᵢ. Write Sᵢ for its sum.

## Inputs from Study 855, Sections 5–12

Minimum degree is at least four. Call vertices of degree four low and all others high. Low vertices form an independent set. At a low vertex the four mixed matchings are each uniform on the same four-element set, with 14 occurrences per value in each matching.

```
R = {0,1,2,4},       Rᵢ = R or −R,       Sᵢ = 0.
```

Thus exactly six other vertices have pure shift zero at a low vertex. If a high vertex has degree d with l low neighbours, then

```
d = 5  ⇒  l ≤ 3,       d = 6,7  ⇒  l ≤ 4,       l ≤ d.
```

# 3  Counting across a pure pair

Suppose the matching from i to j is pure of shift h. Classify intermediate rows by membership in Dᵢ alone, Dⱼ alone, both or neither. Let A list hkj in the first class and B list hik in the second. Write C for the combined sum of both lists.

Remove the direct route and all pure-pure routes. The remaining increment multiset W does not depend on the starting column a. Indeed the increments in (1) are seven zeros and eight of each other residue, and the removed ones are constant.

## Summing for each input

Add k=i in (1), duplicating the direct route. The sum of all first steps is zero, so the second steps sum to h. Their pure terms hkj sum to Sⱼ, since they negate the pure terms in row j. Thus

```
Σ(k ∈ Dⱼ) dkj(Pik(a)) = h − Sⱼ.
Σ W = C + Sᵢ − Sⱼ + h       (mod 7).                      (2)
```

The second equation adds back the first-step mixed sum Sᵢ. At a common intermediate the two steps combine to one term without changing the sum. Retaining h will be essential to excluding equality.

# 4  Disjointness already excludes 128

Suppose i and j are low with disjoint mixed neighbourhoods. Every retained route has one mixed step. Over all 56 inputs each route uses its four possible increments 14 times each. This holds for a mixed second step since the first is a bijection.

Divide the integer frequencies by 14 before taking the first moment modulo seven. The left side gives four copies of W. Each route contributes four times its pure shift, since its mixed support sums to zero. Equation (2) now gives

```
4 Σ W = 4C,        Σ W = C+h,        h = 0.                (3)
```

Cancellation of 14 in a congruence modulo seven would be invalid. The divisibility holds in each actual count.

## A direct contradiction at equality

By Sections 13 and 14 of Study 855, equality at 128 would give 12 low vertices of each type, with all high vertices of degree five. A high vertex meeting both types would need seven slots for the union of their reversed supports, impossible at degree five.

Thus (3) applies to all 12 opposite-type low vertices at each low vertex. There are only six zero-shift slots. We next exclude every count through 135.

# 5  A unique common intermediate

Keep both endpoints low. Suppose there is one common mixed neighbour and h is nonzero. Negate all labels if needed to set Rᵢ=R and Rⱼ=σR for a sign σ. We may exchange the ends for equal types. Multiplication by 2 or 4 preserves R, leaving three cases.

```
(σ,h) = (+1,1), (−1,1), (−1,3).
```

A and B each have three entries. The six singly mixed routes contribute frequencies divisible by 14 and all routes together give 56 copies of W. The common route is therefore divisible by 14 entry by entry. Denote its normalised four-term multiset by N. Addition below is multiset addition.

```
4W = N ⊎ Σ(a ∈ A)(a+R) ⊎ Σ(b ∈ B)(b−σR).
Σ N ≡ 4h    (mod 7).                                    (4)
```

The common route has displacement x−σy, with x and y each uniform on R. Dependence is allowed. Regard the 56 pairs as a bipartite multigraph on four vertices on each side, of degree 14.

Every left subset sends at most the capacity of its neighbourhood, giving a perfect matching by Hall's theorem. Removing perfect matchings successively gives 14 permutations. The frequency vector of N is the average of their frequency vectors.

# 6  Integer tests on four entries

Each seven-digit string gives weights on residues 0 through 6. Every such vector w gives a necessary inequality. Only 24 permutations of R enter the minimum. The sum condition in (4) leaves 30 candidates for N per case.

```
Σ(r ∈ N) w(r) ≥ min_π Σ(x ∈ R) w(x−σπ(x)).
```

## Equal types, shift one

```
2330012    2012120    1202013    1122300    2023131
1010110    1122033    4200314    2053164
min = 4,3,3,3,5,1,4,4,8                  N = 0236
```

## Opposite types, shift one

```
3120201    0122312    0121010    0200111
2332110    0312223    3131202    5310420
min = 4,5,2,2,5,6,5,6                     N = 1244
```

## Opposite types, shift three

```
3210210    0122312    1111000    0012312
0111010    0301122    0422233    0263041
min = 4,5,1,3,1,3,8,6                     N = 1245
```

The last line in each group records the successive minima and the sole remaining N. For example 0236 means one occurrence each of 0,2,3,6. All tests use integers and require no numerical solver.

# 7  Six shifts and one shared route

Sort A and B separately. There are 84 choices for each three-term multiset. For every pair insert N from Section 6 into (4) and test divisibility by four at each residue. Neither opposite-type case survives. Five pairs remain for equal types, each with one occurrence of every residue in W.

```
A            024       056       113       145       344
B            025       556       116       145       234
```

To reproduce this enumeration encode seven counts as hexadecimal digits, residue zero least significant. Every digit is at most 6+4=10 so there are no carries. A bitwise AND with 3 on each digit must vanish. The independent checker adds the counts separately.

## Restrictions at each input

Order the first mixed steps x₀,x₁,x₂ by A and let x₃ be the common first step. Order the negatives of the mixed second steps y₀,y₁,y₂ by B and use y₃ for the common route. Then x permutes R. The y entries belong to R and sum to −1. All seven outputs must be distinct.

```
x₀+A₀, x₁+A₁, x₂+A₂, B₀−y₀, B₁−y₁, B₂−y₂, x₃−y₃.
```

# 8  Five rejection certificates

Write a reading as w=(x₀,x₁,x₂,x₃,y₀,y₁,y₂,y₃). Each triple (j,r,c) awards c points when entry j equals r, with indices starting at zero. Every position uses each permitted value 14 times, so the total must be 14 times the sum of coefficients.

```
024 / 025      n=46        min=5          266 < 56 × 5 = 280
(0,2,2)  (1,4,1)  (2,0,1)  (2,2,2)  (4,1,2)  (4,4,2)  (5,0,2)
(6,1,2)  (6,2,2)  (7,0,1)  (7,1,1)  (7,2,1)
056 / 556      n=52        min=2          98 < 56 × 2 = 112
(1,4,1)  (2,4,1)  (3,4,1)  (6,0,1)  (6,4,1)  (7,0,1)  (7,2,1)
113 / 116      n=48        min=1          42 < 56 × 1 = 56
(2,1,1)  (7,1,1)  (7,2,1)
145 / 145      n=40        min=12          658 < 56 × 12 = 672
(0,1,5)  (0,2,5)  (1,0,2)  (2,4,1)  (3,4,1)  (4,1,3)  (4,2,5)
(5,1,6)  (5,2,4)  (5,4,3)  (6,0,2)  (6,2,6)  (7,0,1)  (7,1,3)
344 / 234      n=52        min=4          210 < 56 × 4 = 224
(0,0,3)  (0,4,1)  (3,0,2)  (3,1,1)  (4,2,1)  (5,0,2)  (5,4,1)
(6,1,2)  (6,4,1)  (7,4,1)
```

For each pair retain the n words with distinct outputs among 24×38 candidates and score each. Every minimum times 56 exceeds the required total. For 113/116 every feasible word has x₂=1, y₃=1 or y₃=2, yet these events have only 42 occurrences together.

Consequently two low vertices with nonzero shift have at least two common mixed neighbours.

# 9  A high vertex can consume a zero slot

Call a degree-five vertex with three low neighbours tight. Let i be low and j tight, joined by a pure matching, with no common mixed neighbour. We show hij=0. There are two remaining edges from j to high vertices, with unknown individual distributions.

In the direction towards j let f,g count the increments on these two edges. Their sum is entrywise divisible by seven. Indeed all mixed edges into j give 56 copies of −Rⱼ, and each low edge has counts divisible by 14. Write u,v for the pure first steps to those two edges. Constancy of W and divisibility on all other routes give

```
f(r)+g(r) ≡ f(r−u)+g(r−v) ≡ 0    (mod 7).
```

For u distinct from v, f modulo seven is invariant under a nonzero shift, hence constant. Its support has at most five entries, so the constant is zero, and likewise for g. For equal shifts combine the two terms.

Now divide actual counts by seven. Each single route contributes eight units and a combined pair contributes sixteen. Each second-step matching uses every input, contributing in aggregate 56 copies of −Rⱼ. From (2) and the normalised first moment,

```
8 Σ W ≡ 8(C + Sᵢ − Sⱼ) ≡ 8(Σ W − h)    (mod 7).
```

Hence h=0.

# 10  Consequences of a small degree sum

Let E count mixed pairs and L count low vertices. At a high vertex v let dᵥ and lᵥ be its degree and number of low neighbours. Reuse X for the total high-degree excess above five. Suppose E≤135. Then

```
X = Σ(dᵥ−5),        2E = 280−L+X,        L ≥ 10+X.
```

For every low vertex i, at least L−7 other low vertices have nonzero shift from i. Each such pair has at least two common mixed neighbours, giving

```
2(L−7) ≤ Σ(v ∈ Dᵢ)(lᵥ−1).
```

By Section 2, lᵥ−1 is at most 2+(dᵥ−5), with two extra units allowed only when dᵥ≥8. If some k has degree at least eight, its degree is at most 5+X, below L. Choose i low outside its neighbourhood. Let b count neighbours of i with degree at least eight.

```
3b+3 ≤ X,         2(L−7) ≤ 8+X−3+2b.
```

The latter bound removes at least three excess units at k. Substitution of L≥10+X gives a contradiction. Hence no such k exists. If X is positive, omit any vertex with positive excess in the same manner. We obtain

```
2(L−7) ≤ 8+X−1,           X ≤ 1.
```

# 11  Summing to obtain 136 pairs

All high vertices now have degree five except possibly one of degree six. A tight vertex has three direct low neighbours. Its two high neighbours cover at most 6+X further low vertices. Since 9+X<L, there is a low vertex neither adjacent to it nor sharing a mixed neighbour with it. Section 9 forces a zero shift.

Let K count tight vertices. Of the six zero slots at each low vertex, at least K slots in total go to high vertices. There are at least L(L−7)+K ordered low pairs of nonzero shift, each using at least two common-neighbour incidences.

```
2L(L−7) + 2K ≤ Σ lᵥ(lᵥ−1),              Σ lᵥ = 4L.
```

Substitute l from zero to three at degree five and zero to four at degree six to obtain

```
3l(l−1) ≤ 4l + 20(d−5) + 6 [d=5 and l=3].
6L(L−7) ≤ 16L + 20X.
```

For X=0 we have L≥10 and the left side is at least 18L. For X=1 we have L≥11 and it is at least 24L. Both are impossible. Thus E≥136.

As in Study 855, Section 13, at least 2584 neighbourhood triples per root are mixed at some base branch, giving at least 8,398,000 overall. These triples cannot directly be counted as copies.

# 12  Five readings detect two-cycles

Identify the columns by any bijection with pairs (x,y), with x modulo seven and y from zero through seven. For t=0,1,2,3,4 take the labellings

```
bₜ(x,y) = x + ty      for y < 7,        bₜ(x,7) = x + t².
```

Each fixed y gives all seven colours, so every labelling is balanced. Two distinct columns agree on at most two tests. Within the first seven layers compare distinct affine functions. Within the last layer the difference is a nonzero constant. A cross-layer comparison gives at most two roots.

## Two steps of the same matching

For a pair of distinct rows write p for the permutation in one chosen direction. The first step takes a to c=p(a). Reuse c as the starting column to obtain e=p(c). Both steps apply the same permutation in the same direction. Define

```
Hₜ(a) = [ bₜ(a) ≠ bₜ(c) ] [ bₜ(a) = bₜ(e) ].
```

If e=a, at least three tests hit because c differs from a. For e distinct from a at most two tests hit. A hit on a pure matching would require a nonzero shift h satisfying 2h=0, impossible modulo seven.

```
Σ(t=0,…,4) Hₜ(a) ≥ 3        ⇔        a lies in a 2-cycle of p.
```

# 13  A threshold limit and a local alternative

Five is minimal for the following uniform threshold rule. It must work for every fixed-point-free permutation on 56 points, use predetermined balanced seven-labellings, and decide each start solely by whether its hit count reaches a fixed threshold.

With two through four tests the first two give only 49 colour pairs. Some a and e agree on both tests. A transposition on these points scores at most two hits. Choose c outside their two colour classes and use a three-cycle a,c,e. Then a scores at least two. Complete each permutation by a cycle on the remaining points. No fixed threshold works. For one test a same-colour transposition already scores zero.

## Three swaps at a fixed start

If tests may depend on a, choose three columns of different colours, all distinct in colour from a. Swap the colour of a with each of these in turn, starting afresh each time. At least two hits occur exactly when a belongs to a two-cycle.

For e=a only the original colour of c could cause a miss. Swapping with c itself moves that colour away. For e different from a a hit needs the original colour of e, and swapping with e itself spoils the equality.

# 14  Thirty qualifying starts per copy

Fix the edge zt. If Pij exchanges columns a,c, the following ten vertices induce a Petersen graph. Each of the four cells meets one row and one column vertex, and two crossed matching edges pair the cells.

```
z, t, i, j, a, c, (i,a), (i,c), (j,a), (j,c).
```

To see this directly, label z,t by the two-subsets 12,34, i,j by 35,45, and a,c by 15,25. Label the four cells in order by 24,14,23,13. Adjacency is precisely disjointness of subsets. Unique coordinates and the absence of triangles and quadrangles exclude extra edges.

Conversely a copy through zt determines two further neighbours at each endpoint. Each pair of opposite-side labels has its unique common neighbour in the copy, necessarily the indicated cell. The third edge at a cell must lead to its opposite cell.

## The exact global identity

Take one direction for each unordered base edge and one direction for each unordered row pair. Let D count qualifying starts over these choices and P count distinct copy vertex sets. A copy has 15 edges, contributing two starts at each edge.

```
D = 30P.             P > 0   ⇔   D ≥ 30.
```

Counting both orientations of every base edge changes the coefficient to 60.

# 15  Many mixed pairs on at least one test

Extend Section 12 to all seven t. Take distinct tests t,u. Each colour pair occurs once among the first seven layers. The last layer repeats seven pairs, on the line of constant difference u²−t².

A matching pure on both tests must have equal shifts, since translation preserves the line of multiplicity two. Write h for their common value. Outside the last layer and the layer y=t+u, the matching must send (x,y) to (x+h,y). These 42 columns also force h nonzero.

Fix the source row. Pick witnessing tests for each matching pure on at least two. Two matchings with the same h would agree on some input since both follow the same rule on at least 42 columns, contradicting Latin uniqueness. Thus at most six such matchings leave any row, giving at most 168 pairs.

```
1540 − 168 = 1372.
5 tests     Σ Eₜ ≥ 4 × 1372 = 5488,      max Eₜ ≥ 1098.
7 tests     Σ Eₜ ≥ 6 × 1372 = 8232,      max Eₜ ≥ 1176.
```

A matching with a two-cycle cannot be pure on two tests because the common shift would be nonzero. These maxima concern the prescribed families. Section 11 gives 136 for every single balanced labelling.

# 16  A simultaneous model of 56 tables

Consider the three sign conditions of Study 854 on every table, reciprocal matchings and mixing of every row pair on all seven tests. Do these force a two-cycle? The following model answers in the negative. It keeps the one-step conditions and omits the distinct-route requirement (1).

Use the following eight permutations Q on eight points in image order, indexed from zero. The three families I,J,K below show indices 0 and 1. Indices 2 through 6 are identities.

```
Q    01234567    12045673    20356714    35710246
     47162350    54607132    63471025    76523401
I    23560147    23014567
J    23470156    23014567
K    01452367    01672345
```

Index rows by (h,i) with h modulo seven and i from zero to seven. Retain columns (x,y). Define a bijection F per row and compose from right to left.

```
F(h,i)(x,y) = (x+h, Kₕ(Q[Iₓ(i)](Jₕ(y)))).
Puv = F(v) F(u)⁻¹.
```

At fixed input, different h give distinct first coordinates. Within a given h the columns of Q separate the outputs. Thus every table is Latin, with inverse readings on reversal.

# 17  Three signs and short cycles

Relative permutations of distinct seed rows have no two-cycles, checked on eight by eight row choices and eight inputs. For different h a nonzero first-coordinate shift excludes cycles of lengths one and two. For equal h and distinct i, Puv on each first-coordinate block is conjugate to a relative permutation of seed rows.

Write even as 0 and odd as 1. The parity vectors for seed rows, columns and fixed-symbol inverse readings are

```
r = 00110110,          c = 00111001,          d = 11110000.
```

All maps I,J,K are even. Permutations of first-coordinate blocks are even because the block size is eight. Substitution gives the following sums modulo two for all i,y,w.

```
Σₓ r[Iₓ(i)] = 0,     Σₕ c[Jₕ(y)] = 0,     Σₕ d[Kₕ⁻¹(w)] = 1.
```

The first makes every F and every relative permutation even. The second gives even row-to-output readings at fixed input. The third gives odd row-to-preimage readings at fixed output. Passing to a table based at any row merely reselects the input or composes preimages with an even map.

# 18  Full mixing alone is insufficient

In the model of Section 16 first replace x by 2x on layer y=0, leaving the other layers unchanged. Use the seven labellings on these coordinates. Compare the two outputs of F(u),F(v) at the same original input to read the increment of Puv.

Restrict to x from 2 to 6 where Iₓ is the identity. The second output coordinate is then a fixed permutation of y for each row. If distinct inputs go to layer zero, either of these inputs gives a difference varying with x.

If the inputs going to layer zero agree then the two h must differ, or a column of Q would repeat. Write δ for their difference. The shift at zero is 2δ. A constant shift would require the offset multiset on the other seven layers to be invariant under adding δ.

```
{t, 2t, 3t, 4t, 5t, 6t, t²}.
```

An invariant seven-term multiset under a nonzero shift uses each value once. The displayed set is all zero for t=0 and omits zero otherwise. Thus each test has 1540 mixed pairs and no matching has a two-cycle.

All indirect routes in this model coincide with the direct one, violating (1). Indeed Pvw Puv=Puw, so the same endpoint would recur in (1).

# 19  Checks and the remaining condition

Lean 4.19.0 checks 60 theorems. Each of the 25 weight vectors in Section 6 is checked on all permutations. Sections 7–8 check shift combinations and five pointwise bounds, then sum over arbitrary lists of 56 words with uniform marginals. The incidence theorem derives 136 under the stated counting inputs.

For any derangement on 56 points Section 12 identifies the points passing the five tests with the fixed points of its square. The seed, parity and offset checks of Sections 16–18 also run in the kernel. The graph reductions, matching decomposition, ten-vertex correspondence and block construction include written arguments, detailed in the verification guide.

The independent program generates readings in reverse. It tests all 172,480 triples with a distinct from c, the 56 example tables and 10,780 mixing conditions. Reconstructing ten-point sets from every directed edge in the Petersen and Hoffman–Singleton graphs gives 1 and 525 different copies respectively.

## The precise remaining question

Can (1) force at least three hits at one start in a real grid? We have a lower bound on mixed pairs and an exact test for copies. A positive global Petersen bound and the existence question at degree 57 remain unresolved here.
