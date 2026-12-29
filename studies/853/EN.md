# Absolute bounds for transport weights

*Four-point signs, sparse supports and even tables*

Zijia Zhang  ·  2026-12-30  ·  Working paper, not peer reviewed

Research, writing and formalization assisted by ChatGPT.

Assume a simple strongly regular graph with parameters (3250,57,0,1). For each separated triple, subtract the even-permutation indicator from the number of transpositions in its transport. Sum the absolute values to obtain W, or cap each absolute value at four before summing to obtain K. Each unordered triple counts once.

## Theorem A    Absolute bounds

```
K ≤ 6,922,916,000                 W ≤ 7,773,584,000
3W + 2K ≤ 34,614,580,000
```

These bounds require no input on the number of Petersen copies, the sign distribution or the number of corrected tables. The first two equalities cannot hold together. We weight each odd transport by its transposition count. The sign identity on four vertices then links the load on three tables to a global budget.

## Theorem B    A gap for odd transports

Let O count triples with odd permutation. Below 456,300 only 0, 338,800 and 344,960 remain possible. If every table has an even number of even permutations, then O is zero or at least 813,000. This last hypothesis allows individual odd permutations.

Attainment and the exclusion of zero Petersen copies remain open here. Section 16 separates the written arguments from the Lean proofs and independent checks.

# 1  From neighbourhood matchings to weights

Adjacent vertices have no common neighbour. Two distinct nonadjacent vertices have a unique common neighbour, their centre. Thus triangles and quadrangles are absent. Write P for the number of vertex sets inducing a Petersen graph. A table is indexed by an unordered nonedge i.

## Transport in three steps

For a nonedge uv define F(u,v) from N(u) to N(v). It fixes the centre o and sends every other x to the centre of x and v. Uniqueness gives the inverse by reversal. Choose orders of the neighbourhoods and let b(uv) be the parity bit of this bijection, with one for odd.

Compose around an independent triple u,v,w. Consecutive entries in a fixed trajectory are equal or adjacent. Three distinct entries would form a triangle. Three equal entries give a common centre. In that case equality of two entries already forces all three to be that centre.

Call a triple separated if it has no common centre. Equality of the first two entries forces both to be o and the third to be the centre of o and w. Cyclic rotation gives precisely three fixed trajectories. Deleting them leaves a derangement of 54 letters. Changing the starting point or orientation only conjugates or inverts the transport.

```
ε = b(uv) + b(vw) + b(wu)   mod 2
t = # 2-cycles       w = t − 1 + ε       a = |w|       k₄ = min(4,a)
```

Here O counts terms with ε equal to one. This differs both from the number of odd weights and from the vertex statistic called O in Study 852.

Below, a face means an unordered independent triple. Totals use only separated faces unless central faces are explicitly specified. Transpositions are counted in the disjoint cycle decomposition.

# 2  The exact budget of a table

Outside a nonedge, 3250−2−113=3135 vertices are adjacent to neither endpoint. Removing the 55 other neighbours of the centre leaves 3080 separated choices. Let M count tables and N count unordered separated triples.

```
M = 3250 × 3192 / 2 = 5,187,000      N = 3080M / 3 = 5,325,320,000
```

## What a transposition counts

Label the two neighbourhoods off the centre by matched pairs xⱼ,yⱼ. Choose two indices j,l. Their two matching edges and the centres of the two crossed pairs give a hexagon. The crossed centres are distinct, since otherwise one vertex would share two neighbours with u. Conversely, a hexagon with u,v as midpoints of two opposite pairs recovers exactly those two matching edges.

The third midpoint comes from the remaining opposite pair. The three midpoints lie off the cycle and are independent by the short-cycle exclusions. Traversing twice in midpoint order gives a transposition. Conversely a transposition uses no stationary step and recovers that hexagon. If the midpoints have a common neighbour, adjoining it completes a Petersen graph. Each copy through uv gives one such hexagon by deleting the centre of uv and its three neighbours in the copy.

Write pᵢ for copies through i. Each copy has 30 nonedges. Let T count transpositions over separated triples.

```
pᵢ + ∑(τ ⊃ i) tτ = 1540             ∑ pᵢ = 30P
T + 10P = 1540M / 3 = 2,662,660,000
```

The number 1540 chooses two of 56 matched edges. The divisor three comes from the three tables through a midpoint triple. It is independent of how many hexagons one Petersen graph contains.

# 3  Counting with four-point signs

Let rᵢ count odd transports on table i and let vᵢ sum their transpositions. Let U sum transpositions on all odd separated triples. On four independent vertices the sum of the four face bits is even, since each of six pair bits occurs twice. Central faces use the sign of the full transport.

## Counting the fourth vertices

Fix a separated triple. Remove it and the union of its neighbourhoods. The three centres are distinct, giving union size 3×57−3=168. For each centre o also remove surviving vertices of N(o). The two endpoints have gone. The other 55 avoid adjacency to both endpoints. Exactly one is adjacent to the third vertex, since o is nonadjacent to it.

Two centres already share one original vertex and cannot share another. The number of fourth vertices with three further separated faces is exactly

```
3250 − 3 − 168 − 3 × 54 = 2917.
```

When the original face is odd, every extension gives at least one more odd face. For a given pair, distinct fourth vertices give distinct faces. The three rᵢ thus sum to at least 2917+3. Multiply by the original t and sum over odd faces.

```
2920U ≤ ∑ rᵢ vᵢ ≤ 1540 ∑ rᵢ = 4620O
146U ≤ 231O
```

An odd permutation may have 27 transpositions, yet their mean over odd transports, when defined, is at most 231/146.

For an odd face τ the contribution is tτ times the sum of its three rᵢ. Collecting by table leaves rᵢ fixed and sums the other factor to vᵢ. This count also allows quadruples with all four faces odd.

# 4  A joint inequality for the two weights

The following inequality is pointwise. For an even permutation with t zero we have equality. For positive t and even sign, substitute a=t−1 and use k₄ at most four. For odd sign, a=t and we need only k₄ at most t.

```
3a + 2k₄ + 5ε ≤ 5 + 3t + 2εt
3W + 2K + 30P + 5O ≤ 34,614,580,000 + 2U
```

Insert the mean constraint of Section 3. Since K cannot exceed W this also bounds the clipped mass separately.

```
3W + 2K + 30P + (134/73)O ≤ 34,614,580,000
K + 6P + (134/365)O ≤ 6,922,916,000
```

## The cost of treating permutations separately

Using only the pointwise estimate 4k₄ ≤ 4+3t and Section 2 gives 7,322,315,000. The improvement is 399,399,000. Odd transports cannot consume the transposition budget freely.

## Equality in the clipped bound

Attaining the absolute constant forces P=O=0 and W=K. Every term must satisfy 5k₄=5+3t. With even sign only t=0 or 5 remains. Each table must have 308 entries at five and 2772 at zero. The signed sum on each table is −1540. These are necessary conditions and no realization is supplied.

# 5  Rounding the untruncated bound

An even permutation has at most 25 transpositions. After 26, the remaining two letters must swap since they cannot be fixed. But 27 transpositions give odd sign. Write nᵢ for the number of even transports with positive t on table i and Aᵢ for the sum of its absolute weights.

```
1540 ≤ pᵢ + vᵢ + 25nᵢ
Aᵢ = 4620 − pᵢ − rᵢ − 2nᵢ
```

The second identity starts at 1+t per entry, deducting one for odd sign and two for even sign with positive t. If nᵢ is at least 62, then 15nᵢ is at least 930. If it is at most 61, subtracting 10nᵢ from the first bound still leaves at least 930.

```
930 ≤ pᵢ + vᵢ + 15nᵢ
15Aᵢ + 13pᵢ + 15rᵢ ≤ 15 × 4496 + 2vᵢ
```

Sum over tables and divide by three, then apply Section 3.

```
15W + 130P + 15O ≤ 15 × 7,773,584,000 + 2U
W + (26/3)P + (288/365)O ≤ 7,773,584,000
```

The estimate a ≤ 1+t alone gives 7,987,980,000. If W reaches its constant then P=O=0. Exactly 62 entries on each table have positive t. Their total deficit from 25 is only ten, so each t is at least 15. They contribute four after clipping, the others one. Thus K=N+62M=5,646,914,000.

# 6  Few odd faces force two ranges

In Sections 6–12 assume O is below 813,000. We start with the four-point signs alone, before using any Latin squares of matchings.

## Fix one nonedge

Let table uv have r odd faces. For each odd uvw, at most r−1 of the 2917 fourth vertices make uvx odd too. For every remaining x exactly one of uwx and vwx is odd. Charge the ordered choice (w,x) to that face.

A charged face contains exactly one endpoint of uv. Once the face is specified there are at most two orders of its other vertices. Each odd face therefore receives at most two charges, giving

```
r max(0,2918−r) ≤ 2O.
```

For 750 ≤ r ≤ 2168 the left side is at least 750×2168=1,626,000, impossible. Low tables have at most 749 odd faces and high tables at least 2169. Let S be one on high pairs and zero elsewhere, with k high pairs.

```
2169k ≤ 3O                 k ≤ 1124
```

## Recovering each sign from majorities

Every independent triple has at least 2917 extensions with three separated new faces. For a central triple, avoiding the triple, its three neighbourhoods and the centre's neighbourhood leaves at least 3019. Each original pair has at most 911 exceptions to agreement of the new sign with S. Since 2733 is below 2917 we can avoid all exceptions. The four-point identity recovers the original bit exactly as the sum of its three S bits modulo two.

# 7  Realizing the signs by reordering

For cross-centre matching identities we must realize S by actual neighbourhood orders. Write g=b+S, computing sign bits modulo two. Section 6 makes the sum of g zero on every independent triple.

## Vertex potentials

Fix a base vertex b₀. For any v choose z outside the closed neighbourhoods of b₀ and v, and set the following bit. Distinct nonadjacent choices z and z′ agree by the two triangle relations with b₀ and with v. If adjacent, compare each with a new point outside the four closed neighbourhoods. At most 4×58 vertices are forbidden.

```
h(v) = g(b₀,z) + g(z,v)
```

Using one common z at both ends of a nonedge gives g(uv)=h(u)+h(v). Swap two positions in each neighbourhood with h equal to one. This realizes S while preserving all cycle types.

## Faces with a unique high pair

Among the 3080 separated faces on a high pair, each other high pair spoils uniqueness on at most one face. Faces with a unique high pair are odd and counted without overlap. Conversely every odd face meets a high pair.

```
k(3081−k) ≤ O ≤ 3080k               U ≤ 1540k
```

Up to k=1124 the lower bound increases and already reaches 814,388 at k=292. Thus k is at most 291. The last inequality charges the t of each odd face to one incident high table.

# 8  An extra identity from a Latin square

Work over the binary field. Let A be host adjacency. On directed edges D(zu) is the row sum of u in S restricted to N(z), and zero elsewhere. For nonedge uv with centre z, let C(uv) be the parity of the odd faces among 55 central choices. Summation gives the first identity. The second uses the construction of Study 352.

```
S(uv) = C(uv) + D(zu) + D(zv)
C(uv) = (AS+SA)(uv) + D(uz) + D(vz)
```

## Derivation of the second identity

Use rows t in N(z) except v, with columns b and symbols c in N(v) except z. Write [t,b] for the centre of t and b. Require [u,b] adjacent to [t,c], taking c=b at t=u. Rows are branch matchings. Repetition in a column would give two paths of length two from [u,b] to c, or a triangle for c=b. This is a Latin square of order 56.

The sum of row, column and fixed-symbol permutation bits vanishes. Starting at row-column, pass to row-symbol, symbol-row, symbol-column, column-symbol, column-row and back. Each of the three coordinate reversals costs 1540 swaps. The row sum is C.

Column b follows z → [u,b] → v with outputs z and b swapped. Fixed symbol b follows z → b → u → v. Both delete v mapping to z. Deletion offsets, extra swaps and the constant uv bit cancel in 56 repetitions. As [u,b] ranges over N(u) except z, the sums give the stated second identity.

For instance, the column route sends u first to itself and then to z, producing b after the swap. An ordinary t reaches the point matched to [u,b] in branch t and reads its label. The fixed-symbol route first reaches [t,b] and reads the label after matching back to branch u.

# 9  From nonedge signs to a sparse matrix

Set B=D+Dᵀ and Y=S+B. At nonedges uv, (AB+BA)(uv) is B(zu)+B(zv). At edges AS+SA equals B, while AB+BA vanishes by triangle freeness. Diagonal terms cancel in pairs. Adding the two identities of Section 8 yields

```
Y = AY + YA.
```

Each row sum of D vanishes because a marked pair contributes twice at its centre. Its column sums equal the row sums of S by uniqueness of centres. Thus Y is symmetric, has zero diagonal and even row weights. Each marked nonedge contributes at most two entries to D, so the graph of Y has at most 3k edges.

## At most 155 high pairs

Suppose 1 ≤ k ≤ 155. Let L be the nonzero rows of Y. Positive degrees are at least two, so L has at most 465 vertices. The columns of AY outside L vanish. By the displayed equation its rows outside L vanish too.

For any set of h vertices let I count internal directed edges and let qₓ count neighbours in the set for exterior x. Each ordered nonadjacent pair inside supplies at most one exterior common neighbour, hence

```
∑ qₓ = 57h−I           ∑ qₓ(qₓ−1) ≤ h(h−1)−I
|{x outside ∶ qₓ odd}| ≥ ∑ [qₓ−qₓ(qₓ−1)] ≥ h(58−h).
```

Apply this to a column support of Y. We obtain h(58−h) ≤ 465. Even h is at most eight or at least fifty.

# 10  Covering the edges by ten vertices

Let h(v) be the degree in Y and q(u) the number of host neighbours of u in L. For a Y-edge uv, each host neighbour x of u outside L sees u in column v. Since (AY)(xv)=0 it must see another point in that column. Distinct x need distinct partners, by the absence of quadrangles.

```
57−q(u) ≤ h(v)−1               q(u)+h(v) ≥ 58
```

There are at most 18 vertices of degree at least 50 since the degree sum is at most 930. Each has a Y-neighbour of degree at most eight, so its q is at least 50. Every Y-neighbour of a vertex of degree at most eight also has this q bound. Consequently the vertices in L with q at least 50 cover all Y-edges.

Eleven such vertices would have host neighbourhoods in L intersecting pairwise in at most one point. Their union would contain at least 550−55=495 vertices, a contradiction. Take an inclusion-minimal subcover R of size j. Every cover vertex has a Y-neighbour outside R.

## The block outside the cover

Let X and H be the submatrices of A and Y from outside R to R. The exterior square block of Y is zero. Applying Section 9 to that block gives

```
XHᵀ = HXᵀ                 1 ≤ j ≤ 10.
```

Inclusion minimality suffices. If a cover vertex has no Y-neighbour outside the cover, deleting it leaves every edge covered. This observation will ensure that the columns in the next step are nonzero.

# 11  Recovering the columns from unit rows

Each cover vertex i has at least 58−j host neighbours outside R adjacent to no other cover vertex. Each other cover vertex adjacent to i removes one internal neighbour and has no common neighbour with i. Each nonadjacent one removes at most one common neighbour. Choose one such exterior point per i. The selected rows of X, in order, form the identity.

Take Z from the same rows of H. Restrict the block identity first to the selected rows and columns and then only to the selected columns.

```
Z = Zᵀ                   H = XZ
```

Each row of Z carries the full support of an exterior Y-row, so its weight is even. Minimality gives no zero column of H and hence none of Z. Each column weight s is even, with 2 ≤ s ≤ j.

## Counting marked nonedges per column

Apply Section 9 to the column support in R. At least s(58−s) ≥ 112 points see it oddly. Restriction to the exterior loses at most j. From the resulting H column discard at most 57 host neighbours. All remaining entries are high pairs in S, and each crossing pair counts once.

```
k ≥ j(112−j−57) = j(55−j)
```

For 3 ≤ j ≤ 10 the right side is at least 156. As k is at most 155 we have j=2, and every entry of Z is one.

Linear independence of all adjacency columns is unnecessary. The private unit rows recover H from the exterior block identity. Only common-neighbour counts enter the estimate on column weights.

# 12  Two stars and two candidate counts

Write R={x,y}. The columns of H coincide on the symmetric difference of N(x) and N(y) outside R. For adjacent x,y the neighbourhoods are disjoint and we remove x and y. For nonadjacent x,y we remove the common neighbour. Either way exactly 112 points remain. Even row weights preclude a Y-edge within R.

Discard the host edges to obtain S. It consists of two disjoint stars with 56 leaves each. Leaves at x are adjacent to y and not x, and conversely. No face carries three high pairs.

## Adjacent and nonadjacent centres

A face with two high pairs consists of a star centre and two of its leaves. The leaves are mutually nonadjacent since both are adjacent to the other centre. When the centres are adjacent the whole face is central. Otherwise the other centre is the unique common neighbour of the leaves, and the face is separated. Let J count separated faces with two high pairs.

```
O + 2J = 112 × 3080 = 344,960
x ~ y       J = 0                       O = 344,960
x ≁ y       J = 2 × 1540             O = 338,800
```

For k from 156 to 291, Section 7 gives O at least 156×2925=456,300. For k zero we have O zero. Including O at least 813,000 proves the general part of Theorem B. The two star patterns are necessary possibilities only. We have not constructed corresponding transports.

The difference 6160 comes from 1540 leaf pairs at each of the two stars. Each pair cancels two incidences in the count by high pairs.

# 13  Quantitative gains for positive O

The deductions in Sections 4 and 5 are 5O−2U and 15O−2U respectively. For positive O the cover by high tables gives more precise constants.

## Three ranges

For O at least 813,000 the fan count bounds the first deduction below by (134/73)O and the second by (864/73)O. For smaller O with k at least 156, Section 7 gives O ≥ 2790k and U ≤ 1540k. The deductions are then at least 10870k and 38770k.

In the remaining positive case k=112, O is at least 338,800 and U at most 172,480. Together the three ranges give

```
5O − 2U ≥ 1,349,040              15O − 2U ≥ 4,737,040
K + 6P ≤ 6,922,646,192
15W + 130P ≤ 15 × 7,773,584,000 − 4,737,040
```

## One more integer step

Summing signs over all separated triples counts each pair bit 3080 times, so O is even. T and N are even, and absolute value preserves parity, so W is even. Divide the upper bound by fifteen and round down to an even integer.

```
W ≤ 7,773,268,196                  (O > 0)
```

Clipping at four can change parity. No such rounding was used for K.

# 14  Why even tables exclude small supports

Suppose every table has an even number of even transports, equivalently every rᵢ is even. For O below 813,000 take S from Section 7 and let dᵤ be its row parity. Sum over the 3135 independent choices for uv, remove C and apply Section 8.

```
0 = S(uv) + dᵤ + dᵥ + (AS+SA)(uv) + C(uv)
  = C(uv) + B(zu) + B(zv) + dᵤ + dᵥ        mod 2
```

Sum around any three neighbours of z. The three C bits sum to zero and hence so do the S bits. All central transports are even and C=0. Thus B(zu)+dᵤ+d(z) is constant at a root, and symmetry and connectivity give a single bit λ on all edges.

Inside N(z), S is the cut defined by row z of D. Each nonempty cut uses at least 56 high pairs, disjoint between roots. There are at most five active roots R. By Section 9, d is the column sum of D, supported on at most 285 vertices.

An edge avoids R and the support of d since 290 vertices cannot meet every edge. Thus λ=0. Edges outside R have equal d bits at their ends. Exterior vertices with d=1, if any, induce minimum degree at least 52. Girth forces at least 1+52+52×51 vertices, impossible.

Each active root z has an exterior neighbour u seeing only that active root. Thus D(zu)=dᵤ=0, giving d(z)=0. Now D is symmetric and supported within R. Active rows have even weight s between two and four, with cut size s(57−s). Activity would require at least three roots and cuts of size at least 110 each, exceeding 291. Hence k=O=0.

# 15  Consequences for corrected tables

## Two different evenness conditions

If every rᵢ is even, Section 14 gives O=0 or O at least 813,000. In the latter case apply Sections 4 and 5 and round W down to an even integer.

```
K + 6P ≤ 6,922,617,528             W ≤ 7,772,942,508
```

For O=0 each separated transport itself is even, a stronger condition. Sections 6 and 7 then give orders in which every nonedge transport is even. The correction δᵢ is the signed sum of w on the table. The budget now forces every correction to be strictly negative.

```
δᵢ = rᵢ − 1540 − pᵢ                  d = # {i : δᵢ ≠ 0}
```

## The full range below 813,000

Each odd face on a low table contains another high pair, so rᵢ ≤ k there. On high tables rᵢ ≥ 3081−k. A vanishing correction requires a high table and pᵢ ≥ 1541−k ≥ 1250. Write Z₀ for the number of zero corrections.

```
Z₀ ≤ 291            1250 Z₀ ≤ 30P            d ≥ 5,186,709
O < 813,000   and   P = 0      ⇒      d = 5,187,000
```

This explains why controlling total weight does not immediately control the number of corrections. With no odd transports every table is corrected. The Study 852 lower bound K ≥ 1714 for even tables and P zero is far below our ceiling. A separate constraint on widespread negative corrections or on cancellation is still needed.

# 16  Proof scope and verification

## Written arguments

Sections 1–2 use the transport and hexagon correspondence of Studies 441, 442, 443, 615 and revised 621. Section 8 restates the Latin-square proof from Study 352. The initial parity elimination of Section 14 appears in revised 621 and Study 638. Study 852 gives the comparison for corrections and clipped mass. Versions are pinned to repository commit 0bdf834db6b5.

## Lean 4.19.0

P853.lean uses finite lists. From cycle lengths at least two summing to 54, it counts even lengths for the sign and proves the even-permutation limit. Face includes the cycle remainder and extension records for odd faces. Row specifies length and budget. Census requires reindexing of incidences for every weight function. The weighted inequality, both absolute bounds and their incompatible equality cases follow from these inputs.

Sparse classification has additional explicit inputs. Lean checks the numerical dichotomy, column restriction, private-row reconstruction, cover bounds and branch arithmetic. The graph-to-record construction, Latin square, switching, existence of the cover, two-star geometry and construction of even cuts remain written proofs. All 46 theorems have axiom reports.

## Independent checks

check.py enumerates 56,224 deranged cycle types and runs a dynamic program on even rows. It reconstructs every transport on the Petersen and Hoffman–Singleton graphs from adjacency, testing 20 and 10,500 separated faces respectively. These are small-model checks. No degree-57 instance is constructed.
