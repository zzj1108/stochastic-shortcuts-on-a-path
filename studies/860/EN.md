# Transport of loads between edge grids

*Weighted projections and paired large components*

Zijia Zhang  ·  2026-12-31  ·  Working paper, not peer reviewed

Research, writing and formalization assisted by ChatGPT.

Assume a simple strongly regular graph with parameters (3250,57,0,1). Count Petersen copies by vertex set, writing P for their number. As in Study 858, remove isolates and single-edge components from each oriented chart and let W sum the positive excess of its remaining order over 144.

## Two global bounds

```
120P + 27W ≥ 322,335,000.
120P + 17W + 80J ≥ 322,335,000.
```

J counts starts with a slot of load at least 16 whose two reindexed flags both lie in components of order at least 401. Use each unoriented base once and count each start at most once per base.

If P=0 then W≥11,938,334. We also obtain W≤23,937,264,000. This upper bound permits zero copies. Positivity of P and existence of the host remain unresolved here.

# 1  Three counting units

Fix an unoriented edge za. The other neighbours of z and a supply 56 row labels i and 56 column labels A. Their unique common neighbour x is a cell. Adjacent vertices have no common neighbour and distinct nonadjacent vertices have exactly one. Thus there are no triangles or quadrangles.

Endpoints, labels and cells account for 2+112+3136=3250 vertices. Each cell has only its own labels as outside neighbours. Two cells sharing a coordinate already have a common neighbour. Hence the 55 internal neighbours occupy the other rows and columns once each. Let H be internal adjacency. Exchange the diagonals of each rectangle carrying an internal edge to obtain K.

```
K((i,A),(j,C)) = H((i,C),(j,A)).
```

## Starts, slots and flags

Fix a cell x as a start. Its 55 targets in K are adjacent to it or have a unique internal intermediate w. Each possible first step xw gives one slot. Reading the old base from both ends and then rebasing produces two flags per slot.

There are 92,625 original grids and 185,250 oriented charts. The two flags do not double the number of original starts.

# 2  Demand in one original grid

Define the load d and its even part b. Write B(x) for the sum of even parts at one start.

```
d(x,w) = Σy H(w,y)K(x,y),         b(d) = 2 floor(d/2).
B(x) = Σ(w∼x) b(d(x,w)) ≤ 54.
```

The total load at a start is at most 55 and B(x) is even. The row and column matchings place one flipped target in each other row and column. A load is at most 54 because the target in the row of w cannot be reached via w.

At fixed w restrict K to its 55 internal neighbours. Their degrees are d(x,w) and at most 54 are odd. Write p(e) for the copies through the old base e. Rectangles with two true diagonals correspond bijectively to these copies, with four directed direct routes each, as in Study 857, Section 3.

The four cells, four labels and two endpoints form a cubic graph on ten vertices. Its second layer about a vertex is a hexagon with siblings opposite by girth, giving the Petersen graph. Conversely, diameter two inside a copy forces all four cells from the labels, then degrees force both diagonals.

```
Σx B(x) ≥ 3136×55 − 4p(e) − 3136×54.
Σx B(x) + 4p(e) ≥ 3136.                                      (1)
```

# 3  The reindexed chart

Use the oriented edge (i,z). Its rows are labelled by neighbours of i other than z and its columns by neighbours of z other than i. Write Qaj for the permutation of rows from column a to column j. A flag is an ordered pair of distinct cells in a row.

```
F = ((x,a),(x,s)),          F′ = ((q,j),(q,t)).
x ≠ q,   a ≠ j,   Qaj²(x)=q,   Qsj(x)=q,   Qat(x)=q.           (2)
```

Use Q only for distinct columns. Use (2) as adjacency in G(i,z). Inversion of the permutations gives symmetry. Put u=Qaj(x). In the old grid za the flipped target is the new cell (q,j), since (x,a) meets (u,j) and (u,a) meets (q,j).

When q=x the route is direct. Otherwise the target's neighbour (x,s) in new row x is the intermediate w. The neighbour of (x,a) in new row q fixes t uniquely. Thus the degree of F equals d(x,w). See Study 858, Sections 4–6.

# 4  The two readings of a slot

In the original grid za fix x=(i,A) and the first step xw. In host vertex names the flag of Section 3 is (A,w). Indeed A is the common neighbour of x and a and is the new cell (x,a).

Read the original base from the other end by transposing it. Rebase to (A,a). The same slot now gives the flag (i,w).

```
G(i,z)        (A,w)           d(x,w)
G(A,a)        (i,w)           d(x,w)
```

The flipped relation K is unchanged under transposition because H is symmetric. The two degrees agree slot by slot. The flags belong to different charts and their component sizes may differ. The vertex w marks only the first step.

# 5  Between two specified charts

Given (i,z) and (A,a), a pairing must use the old base za and the unique common neighbour x of i and A. In fact z,i,x,A,a form a pentagon in this order. A second start would give a quadrangle.

One start has 55 slots, but their combined even load is at most 54. At most three slots at that start can have load at least 16.

## Recovering the old slot

A flag (A,w) in G(i,z) recovers the shared new row x and the column a of its first cell. Thus za,x,w are fixed. Each flag occurs once in the global two-ended count.

For fixed (i,z) there are 56 choices of a and 56 labels A for each. This gives 3,136 possible partner charts. As a row or column label of an old grid the chart occurs 56 times.

# 6  A separate absolute upper bound

Remove isolates and single-edge components from each chart, retaining all leaves of other components. Write m for the retained order, s=max(m−144,0), and W for the sum of s. Let q count removed single edges and e count retained edges with both endpoint degrees at least two.

Call vertices of degree at least two high. Sum d−2 over them to get T. Each leaf meets a high vertex. With h high vertices and l leaves, 2h+T=l+2e.

There are 172,480 inputs in (2) before removing square returns. A return corresponds to two true diagonals, accounting for 4p(iz) inputs. Hence

Splitting the arcs by leaves and high vertices gives the first line. Use 2h+T=l+2e to eliminate the leaf term.

```
l + 2h + T + 2q + 4p(iz) = 172480,       m = l+h.
2m + 6p(iz) + 3q + e + T = 258720.                            (3)
43120s + 129216p(iz) ≤ 43120 × 129216.
```

The inequality follows separately above and below 144. Each copy has 15 edges counted in both directions.

```
43120W + 3876480P ≤ 43120 × 23937264000.                      (4)
```

# 7  Where quadrangle exclusion enters

Here H belongs to a reindexed grid. R and C sum along a whole row and column respectively, including the cell itself. J₀ is all ones. Distinct cells sharing a coordinate already have an external common neighbour. Other distinct cells are adjacent or have a unique internal common neighbour.

```
H² + H + R + C = 56I + J₀.
M = 2H+I,      M² = 225I + 4(J₀−R−C),       M1 = 111·1.
```

On the zero-sum subspace the norm of M is at most 15 since the forms of R and C are sums of squared row and column totals. Put A₀=98M−3J₀. The eigenvalue on constants is 1,470, so the norm of A₀ is at most 1,470.

## A scaled estimate

For any positive r scale the two vectors by 1/√r and √r.

```
Xᵀ A₀ Y ≤ 735 (||X||²/r + r ||Y||²).                        (5)
```

# 8  Weighted projections

Select a union of retained components with n flags. Give each flag F a nonnegative weight w(F). At cell c sort the flags having first cell c by decreasing weight. Let Xk(c) be the kth weight, padded with zeros. Put Yk(c)=1 if c is the second cell of at least k flags, and zero otherwise.

Read a flag edge in both directions. The first cell of the source meets the second cell of the target in H. For a source and a target row, the two unique neighbours in that row determine the target flag. This holds in reverse too. The records over a fixed directed H edge form a matching between its fibres.

## Why sort the weights

If the target cell has k available flags, the matched source weights sum to at most the top k weights. Sum over edges to get

```
Lw = ΣF w(F)d(F) ≤ Σk Xkᵀ H Yk.
Σk ||Xk||² = ΣF w(F)²,         Σk ||Yk||² = n.               (6)
```

# 9  Weighted degree sums on components

Let u be the sum of the flag weights and t the sum of their squares. Denote the entry sums of Xk and Yk by ak and bk. Sorting preserves totals, so Σak=u and Σbk=n. Nonnegativity gives Σak bk≤un.

Expand A₀ as 196H+98I−3J₀. Apply (5) layer by layer in (6) and drop the nonpositive diagonal term on the right.

```
196Lw ≤ 735(t/r + rn) + 3un.
Rn = 3n/196,       Lw ≤ (15/4)(t/r + rn) + Rn u.              (7)
```

## Why use nonconstant weights

Constant weights bound the mean degree but give identical bounds for two components of equal order with equal degree sums. One choice doubles the weight of heavily loaded flags. Another counts only those above a threshold. In both cases all n flags are available on the target side.

We apply (7) to unions of whole components. Then Lw uses full chart degrees because there are no outgoing edges.

# 10  Splitting a load across two charts

Assign a mark j to each component by its order n. Removed flags may use j=0. Let g be the excess of the even part over 14. Give each flag the following charge c.

```
n       1…729      730…1223      1224…1724      1725…
j          0            5              7             9
g = max(b−14,0),                    c₀ = b+g.
δ(j) = j/10−1/4,        c(j) = b−min(g,δ(j)b)     (j>0).
```

Degrees zero and one cost nothing. The extra g from a small component covers any discount on the opposite flag. A loss is possible only when both sides are large.

## A target for a whole chart

Let k be the maximum mark, zero for an empty chart. Write C for the total charge. All decimals are exact rationals.

```
C + 230.72 k² ≤ 1396 + 27s.                                  (8)
```

# 11  The small component estimate

Take a union of retained components of mark zero with total order n≤729. Give weight two to the h flags with b>14 and one to the rest. Then u=n+h, t=n+3h and C≤Lw−14h. The resulting bound from (7) is affine in h, so compare 0 and n.

```
C ≤ n max(Rn + (15/4)(r+1/r), 2Rn + (15/4)(r+4/r) − 14).
n ≤ 200       r = 1
201…400       r = 3/2
401…729       r = 2
```

Up to 144 the bound is at most 1397.39, hence at most 1396 by evenness of C. Compare with the lines below on the remaining intervals. Each quadratic minus a line is convex, so testing the endpoints suffices. Restart the first interval at 145.

```
n ≤ 729      C ≤ 23.5n,       C ≤ 1396 + 27 max(n−144,0).
n ≤ 400      C ≤ 14.3n,       C ≤ 1396 + 17 max(n−144,0).       (9)
```

# 12  The large component estimate

For j>0 put a=1−δ(j). Each charge is at most max(14,ad). Use weight one on the h flags with ad>14 and zero elsewhere. Then u=t=h and C≤14(n−h)+aLw. Again take the endpoints in h.

```
C ≤ n max(14 + 15ar/4, a(Rn + (15/4)(r+1/r))).
n                    j           r
730…900              5           1/2
901…1223             5           1
1224…1724            7           3/4
1725…2615            9           1/2
```

Substituting both endpoints into both terms in each row gives

```
C + 230.72 j² ≤ 27n − 2492.                                 (10)
```

At n=730 the right side is 17,218 and the allowance after the mark is 11,450. The terms give 11,246.5625 and about 11,250.287. For n≥2616 use d≤54 to get C≤18.9n, which gives (10) directly.

# 13  From components to a chart

If the retained order m≤729, all marks vanish. Apply (9) once to the entire retained graph to obtain (8). Applying a bound with a constant term to each component separately would count 1396 repeatedly.

If m≥730 and all marks vanish, use the line through the origin in (9) separately on each component. Then

```
C ≤ 23.5m ≤ 27m−2492 = 1396+27s.
```

## At least one positive mark

Apply (10) to each positively marked component and use C≤27n on the rest. There is at least one deduction of 2492. The sum of squares of marks dominates the square of the largest. Addition gives

```
C + 230.72 k² ≤ 27m−2492.
```

This argument allows several large components in a chart. Its largest mark alone will suffice when the chart is used by many different old bases.

# 14  Combining the two readings

Return to the old grid za. Write kᵢ for the maximum mark of G(i,z) at row i and l(A) for that of G(A,a) at column A. Fix a slot at start (i,A). Its flags have component marks j and h and common degree d.

If either mark is zero the two charges sum to at least 2b. If both are positive, use

```
0.02 jh − δ(j) − δ(h) = 0.02(j−5)(h−5) ≥ 0.
c(j)+c(h) ≥ (2−0.02 jh)b ≥ (2−0.02 kᵢ l(A))b.                (11)
```

## Truncating demand at 3136

Assign integers v(i,A) in any order, taking the smaller of B(x) and the remaining allowance, initially 3136. By (1),

```
0 ≤ v ≤ B(x) ≤ 54,              3136−4p(za) ≤ Σv ≤ 3136.
```

The final coefficient in (11) is at least 0.38, so after summing over the slots at a start one can reduce B(x) to v.

# 15  Bounding the total loss

Let U and V be sums of squared maximum marks on the row and column sides. Each start corresponds to one row and column combination. The square sum of products in Cauchy’s inequality thus factors exactly.

```
Σ(i,A) (kᵢ l(A))² = UV.
Σ(i,A) v(i,A)² ≤ 54 Σv ≤ 169344 < 412².
0.02 Σ v(i,A) kᵢ l(A) ≤ 8.24 √(UV) ≤ 4.12(U+V).
```

Let D(za) be the total of both charges over the slots of this grid. Combining (11) with the lower bound on total demand gives

```
6272 ≤ 8p(za) + D(za) + 4.12(U+V).                           (12)
```

## Why truncate first

Using only the individual caps at 3136 starts would give a square sum bound of 54²×3136. Truncation charges the loss only against the demand needed in (1), even when the actual load is much greater.

# 16  The first global estimate

Sum (12) over the 92,625 unoriented old bases. Each Petersen copy occurs at 15 edges, giving 120P. The recovery in Section 5 identifies the sum of all D with the sum of the chart totals C.

Every chart occurs 56 times in all as a row or column label. Thus the mark term in (12) is covered exactly by the squared mark term in (8).

```
4.12 × 56 = 230.72.
6272 × 92625 ≤ 120P + Σ(C + 230.72 k²)
                        ≤ 120P + 1396 × 185250 + 27W.
120P + 27W ≥ 322335000.                                      (13)
```

## Integer consequences

```
P = 0                       ⇒   W ≥ 11938334.
W ≤ 11938333                ⇒   P ≥ 1.
W ≤ 7143499                 ⇒   P ≥ 1078838.
```

The last line gives a consequence of a proposed cap on W. The direction of (13) prevents it from establishing that cap.

# 17  Counting paired large components

Now split at 400. Use b+g on components of order at most 400 and b−g=min(b,14) on the rest. Write C′ for a chart total. Use (9) on the whole chart if m≤400. Otherwise each component has mean charge at most 14.3.

```
m ≥ 401   ⇒   14.3m ≤ 17m−1052.           C′ ≤ 1396+17s.
```

A slot can fall short of 2b only if d≥16 and both flags lie in components of order at least 401. Count each start with at least one such slot once on its unoriented old base. Let J be the total.

For one such start the loss is the sum of 2g over qualifying slots. We deduct 14 at least once, so the loss is at most 2(54−14)=80. Sum over all starts using (1) without truncation.

```
6272 × 92625 ≤ 120P + ΣC′ + 80J.
120P + 17W + 80J ≥ 322335000.                                (14)
```

# 18  What zero copies would require

Suppose P=0. Equations (13) and (14) hold for the same W. When W is near 11,938,334, (14) requires many slots with large components on both sides. Rounding up gives

```
W ≤ 12000000       ⇒   J ≥ 1479188.
W ≤ 13000000       ⇒   J ≥ 1266688.
J = 0              ⇒   W ≥ 18960883.
```

## What one occurrence means

For example, suppose a start has three slots of loads 18, 16 and 16 with both sides large in each case. It contributes only once. The actual loss is 2(4+2+2)=16. A slot with even one small side contributes no loss.

This example illustrates the counting rule. Its realizability in the proposed host is unknown here.

# 19  Propagation around pentagons

Regard each oriented chart as a vertex. Join two charts by an undirected edge for each start counted in J. Section 5 excludes loops and parallel edges. Each vertex has degree at most 3136, also bounded by the number of flags of load at least 16 in its large components.

Choose one qualifying slot at each counted start. Neither of its flags can be used by another start. This proves the flag bound.

## Counting distinct pentagons

Each edge yields a pentagon z,i,x,A,a. For a given unoriented pentagon there are only five possible old bases along it. After choosing one, the opposite vertex is the start. Hence at least J/5 distinct unoriented pentagons are involved.

Thus P=0 and W≤13,000,000 require at least 253,338 pentagons. This conversion uses the counting argument above. The pentagons are not constructed in Lean.

# 20  Comparison with the previous bounds

Study 858 paired two-step routes from different old bases at the same vertex. Study 859 used both projections on one grid. Here we rebase at the two endpoints of the same old edge and obtain two different grids.

## Three sufficient conditions

All three studies use the same W. Each row shows the integer range guaranteeing P≥1 from the indicated inequality alone.

```
858        130P + W ≥ 55250                    W ≤ 55249
859         10P + W ≥ 7143500                  W ≤ 7143499
860        120P + 27W ≥ 322335000              W ≤ 11938333
```

The sufficient range grows by 4,794,834 integers. The vertex-specific results in Study 859 retain separate value. Global summation loses the variation between vertices.

# 21  Scope of the formal verification

P860.lean uses Lean 4.19.0 and Std. Charges are scaled by 100, rational scales are cleared and the computations use integers. The 67 theorems include reused finite sum and grid lemmas.

## Checked deductions

Reading.transfer proves invariance of the load under transposition. Given grid moment and projection data, weighted proves (7) for rational scales. The lemmas lightData and heavyData build the two estimates from lists of loads. The theorems chart27 and chart17 combine component bounds.

The lemmas chargePair and startCharge check pairing and the inequality for a truncated start. The theorem oldEdgeLoss bounds the loss on the rectangle. The lemma secondWitness gives the loss of at most 80 per start. The proof greedy constructs the clipped allocation. The theorem fromLists derives (13) and (14) from two families of lists, weighted tests and incidence identities.

## Paper arguments

Grid and flag construction, verification of the grid moments, matching projections, component list assembly and incidence counts remain paper arguments. The verification notes list the inputs.

# 22  Independent tests and nonzero loads

The script check.py uses rational arithmetic at every order from 0 through 2615 and checks the slope and initial value for the tail. Four marks on either side and degrees 0 through 54 give 880 paired cases. A fixed seed supplies 300 more rectangular tests of clipping and summation.

## What the smaller graph tests

The program constructs the 50-vertex Hoffman–Singleton graph, checks common neighbour counts for all vertex pairs and tests 12,600 ordered chart pairs in 350 oriented grids. All genuine flipped targets there are adjacent, giving zero loads.

To test nonzero cases, simultaneous cyclic shifts of row and column generate artificial targets. There are 6417 slots of load at least two, using one orientation per edge. Dropping the square condition of (2) also allows projection tests on subgraphs of the crossed matching graph. Both tests concern the code and local estimates only.

# 23  The remaining upper bound problem

We bounded W in two directions. Equation (4) gives an absolute upper bound. Equation (13) gives a necessary lower bound for zero copies. Those two estimates alone leave the following wide numerical range for zero copies.

```
P=0      ⇒      11938334 ≤ W ≤ 23937264000.
```

The identity of Section 6 explains a limitation of controlling high degrees alone. Numerous low-degree nontrivial components can also raise W. Near the lower endpoint, however, (14) forces many actual pairs between large components.

## Further structural information

One can next fix a pentagon and record which first steps have high load for each of its five possible old bases. The definition of J alone allows all five choices. Reducing the upper endpoint also requires constraints on how low-degree flags form nontrivial components under different base changes.

An unconditional positive lower bound for the Petersen count remains open in this analysis.
