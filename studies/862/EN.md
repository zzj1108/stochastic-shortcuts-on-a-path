# Petersen completions from 9-cores

*From a single crossed edge to a global count*

Zijia Zhang  ·  2026-12-31  ·  Working paper, not peer reviewed

Research, writing and formalization assisted by ChatGPT.

Assume a simple strongly regular graph with parameters (3250,57,0,1). Write P for the number of Petersen copies counted by vertex set. We give a direct completion test and refine the aggregate core constraint of Study 861 to a condition on individual components.

## Main results

Every nonempty 9-core component has at least 117 flags. Equality of two row labels at each core edge decides exactly whether its associated hexagon extends to a Petersen graph.

```
1200P + 257W ≥ 3,251,137,500.
120P + 24W + 1311N ≥ 325,113,750.
```

W retains the earlier excess convention. N counts only charts containing certain large components. If P=0 and W≤13 million then N≥10,003. An unconditional bound sufficient to rule out P=0 is still missing.

# 1  The two counts

The host has 92,625 unoriented edges. Each orientation gives a chart G as defined in Section 3. First remove isolates and components consisting of a single edge. Let m be the remaining order, including leaves of other components. Peel vertices of current degree at most eight to form the 9-core. Every subgraph of minimum degree nine or more survives, so the result is independent of order.

```
W = Σ max(m−144,0).
```

Let r be the largest component order of this core, zero if empty. N counts the oriented charts satisfying both conditions below.

```
627 ≤ r ≤ 1830.
∃ component C in the 9-core,   n(C) ≥ 627,   2e(C) > 15n(C).
```

Use internal edges in the second condition. Its witness may be smaller than the largest component. Count each qualifying chart once. Both W and N use all 185,250 orientations.

# 2  Demand in an old grid

For an old edge za label rows by the other neighbours i of z and columns by the other neighbours A of a. Cell x=(i,A) is their unique common neighbour. Girth at least five gives 56² distinct cells, each with 55 internal neighbours, one per other row and column. Write H for internal adjacency. Flip the diagonals to obtain K.

```
K((i,A),(j,B)) = H((i,B),(j,A)).
d(x,w) = Σy H(w,y)K(x,y),      b(d)=d−(d mod 2).
```

Each start x has 55 targets in K, adjacent or reached through a unique internal intermediate w. Each first step xw is a slot of load d≤54. The sum B(x) of b over its slots is even and at most 54.

For fixed w the loads are degrees in K restricted to its 55 internal neighbours. At most 54 are odd. Each copy through za corresponds to a double-diagonal rectangle giving four direct routes, as in Study 857, Section 3. Write p(za) for their count.

Count direct routes by directed starts. Total load is 3136×55−4p(za). Removing one unit for each of at most 3136×54 odd entries gives

```
Σx B(x) + 4p(za) ≥ 3136.                                      (1)
```

# 3  Charts and the two readings

Rebase to the oriented edge (i,z). Write Qaj for the row permutation of the matching from column a to a different column j. Flags are ordered pairs of distinct cells in a row. Each Q below must have distinct columns. Define adjacency in G(i,z) by

```
F=((x,a),(x,s)),          F′=((q,j),(q,t)).
x≠q,   a≠j,   Qaj²(x)=q,   Qsj(x)=q,   Qat(x)=q.
```

Inverting gives symmetry. Set u=Qaj(x). The old flipped target is the new cell (q,j), since (x,a) meets (u,j) and (u,a) meets (q,j). A return q=x gives a direct route. Otherwise w=(x,s) is the intermediate and t is unique. See Study 858, Sections 4–6.

In host vertex names the two readings of the same slot xw give

```
G(i,z)     (A,w)          G(A,a)     (i,w).
```

Transposition preserves K. Both flags have degree d(x,w). The row label and first column recover the start and old base. Each flag occurs once across all double readings.

# 4  Fix a root and allow every row

Root at i. Its 57 neighbours are rows. Each row x has 56 children. Write ρ(u) for the row of child u. The girth and common-neighbour conditions give a perfect matching between any two rows. Each G(i,z) uses the 56 rows other than z.

Keep ordered flags in all rows. Relax Section 3 to crossed adjacency alone, forming Dᵢ. Each G(i,z) is a subgraph.

```
F=(u,v),    F′=(p,q),    F ∼ F′   ⇔   u ∼ q   and   v ∼ p.
```

The diagram shows the ten vertices of three pairwise crossed flags. The three child pairs are (u,v), (p,q) and (l,k). Dashed links are crossed edges.

# 5  A row equality test

Take an unordered edge FF′ in Dᵢ with rows x and r. Uniqueness in each matching excludes adjacency of u to p and of v to q. Let μ denote the unique common neighbour of distinct nonadjacent vertices.

```
k=μ(u,p),        l=μ(v,q).
```

Both centres are children outside rows x and r. They are distinct since otherwise a child has two neighbours in row x. The only possible flag adjacent to both in Dᵢ is (l,k).

```
ρ(k)=ρ(l)   ⇔   F ∼ (l,k) ∼ F′   in Dᵢ.
```

The right side requires a valid flag. If the rows agree, call the row s. The children form the cycle u,q,l,v,p,k. Adjoin the three rows and root. The following two-subset labels realize exactly the disjointness graph. Any extra edge gives a triangle.

```
(i,x,r,s,u,v,p,q,k,l)  ↔  (01,23,24,34,04,14,03,13,12,02).
```

This test applies to every 9-core edge. The third flag need not be in that core or even in the original chart.

# 6  How often a hexagon occurs

Read a hexagon H from the edge in Section 5 at root i. The common neighbours of its three opposite pairs form A.

```
H = (i,x,u,k,p,r),        A = {ρ(k), v, q}.
```

A common neighbour of A must be l. It exists exactly when ρ(l)=ρ(k), the termination test of Study 471. Conversely, choose a root on any hexagon. The two vertices u,p at distance two on it recover the first coordinates. The rows x,r and opposite children recover v,q and hence one unordered rooted edge. Reversal just swaps its flags.

Every hexagon has six readings. Each Petersen copy through i leaves a six-cycle on removing i and its three neighbours. Ordering the two children of one row forces both other orders by crossing, giving two triangles. Thus there are six positive edges per root and 60 per copy.

```
positive rooted edges = 60P.     distinct terminal hexagons = 10P.
```

Counting by chart gives at most 54 choices of z per positive edge. All three rows must avoid z since ρ(k)=z would put u,p in the same column, contrary to Section 3. Thus at most 3240P core-edge tests are positive.

# 7  Pooling across anchors

Distinct flags in Dᵢ have at most one common neighbour. A differing coordinate fixes the opposite coordinate of the common flag by uniqueness. Its row fixes the remaining coordinate by matching. Thus Dᵢ has no four-cycle. Distinct flags in the same row have no common neighbour.

Pool the core flags over all anchors at i into a set Sᵢ. Any flag subset also works. Let eᵢ count all Dᵢ edges inside Sᵢ, even those absent from the cores. Let Mᵢ count unordered pairs from different rows.

```
bᵢ = Σ(t in Dᵢ) binom(card(N(t) ∩ Sᵢ),2).
Σᵢ max(eᵢ + bᵢ − Mᵢ,0) ≤ 60P.                                 (2)
```

The count bᵢ records pairs with a common neighbour, allowing the middle flag outside the set. Both pair sets lie among the Mᵢ possibilities. Their intersection consists exactly of positive edges. Summing with Section 6 gives (2), which can detect a completion across anchors.

# 8  Two steps from a flag

Work inside one connected component of the 9-core of a chart. Let n be its order. Fix a flag F of degree d, with a flags in its row including itself. Each other row gives at most one neighbour. Thus at least ten rows are used.

Suppose there is no crossed triangle through F. Its d neighbours each have at least eight further destinations. These cannot be in the first layer since a triangle gives a copy by Section 5. Distinct branches cannot meet by the four-cycle exclusion. No second destination can return to the row of F.

```
P=0   ⇒   n ≥ a+9d.                                             (3)
```

## A local forcing condition

If n falls below the right side, a crossed triangle through F is forced. Triangle exclusion in the flag graph uses P=0. Girth of the host alone does not exclude triangles in Dᵢ.

# 9  Projecting to two sets of cells

Take any nonempty chart subgraph of minimum degree at least nine. Let X,Y be the sets of cells used as first and second coordinates. They may overlap. Treat them as separate copies and join across by H adjacency.

At any cell in X choose a flag starting there. At least nine neighbouring flags lie in different rows, providing nine distinct H neighbours in Y. The converse holds too. This bipartite graph has no four-cycle, so starting on either side gives at least

```
1 + 9 × 8 = 73
```

cells on that same side. Interchange the sides so x=card(X)≥y=card(Y). For each of the 3136 cells let t count its neighbours in Y. Write R,C for the sums of squared row and column occupancies of Y and e for its internal edge count.

```
Σ t = 55y.      Σ t² = 56y + y² − R − C − 2e.                  (4)
```

Distinct cells in a common row or column, or adjacent cells, have no internal common neighbour. Every other distinct pair has one. Counting ordered neighbour pairs gives (4).

# 10  From 73 to 117

Use set names also for indicators. Write T for the count of H edges directed from X to Y. Pointwise we have the integer inequality

```
(t−1)(t−2) + Yt ≥ 56X + Y + 16X(t−9).
```

For X=0 the difference is a product of consecutive integers or a square according to Y. For X=1 it equals (t−9)(t−10)+Y(t−1), with t≥9. This also handles overlapping cells.

In the sum, ΣYt=2e cancels the internal edge term of (4). Each line occupancy z satisfies z²≥5z−6. Over 112 lines this gives R+C≥10y−672.

```
56x + 16(T−9x) ≤ y² − 120y + 6944.
0 ≤ y² − 176y + 6944.                                        (5)
```

The last step uses T≥9x and x≥y. The quadratic takes values −575 and −16 at 73 and 116. Convexity excludes that entire interval. Both supports and hence the flag count are at least 117.

# 11  Equality and component counts

If n=117 both projections are bijective. Each directed flag edge gives a distinct directed cell edge, so the degree sum is at most T. At y=117 the slack in (5) is 41.

```
1053 ≤ Σ d ≤ T ≤ 1053 + floor(41/16) = 1055.
```

Parity forces degree ten at one flag and nine at the other 116. This is only a necessary condition for equality.

## Capacity of one chart

Fix the first cell (x,a). There are 55 choices of first column j at the neighbouring flag. The square of Qaj fixes its row. The crossed matchings fix both second cells. Thus the original degrees of flags starting at this cell sum to at most 55.

```
floor(55/9)=6.     3136 × 6 = 18816.     floor(18816/117)=160.
```

A chart has at most 18,816 core flags and 160 core components. At most 30 components can have order at least 627.

# 12  Rigidity on exactly ten rows

If a component uses just ten rows, every flag has a neighbour in each of the other nine. Restrict H to the 560 cells in those rows to obtain a 9-regular matrix B. Let f,g count appearances as first and second coordinates in the component.

Along an H matching between rows, the first multiplicity of the source equals the second multiplicity of the target because the flag matching is bijective. Thus

```
Bf=9g,      Bg=9f.
```

By the matrix identity in Section 15, H has norm at most eight on zero-sum vectors. Zero extension from the ten rows and restriction back give the same bound for B there. Hence f−g, with eigenvalue −9 if nonzero, vanishes. Subtracting the mean from f+g similarly excludes eigenvalue nine on that space.

```
f=g=t,        n=560t,        t ∈ {1,2,3,4,5,6}.
```

The upper limit comes from Section 11. A witness for N has a flag of degree at least 16 and therefore meets at least 17 rows.

# 13  Paired charges on a slot

Use each policy separately over the entire graph. Choose one integer mark j per chart and set q=j/100. Write pos for the positive part.

```
A     j=0 or 41…96,       p=0.500,     Q=0.96.
B     j=0 or 39…89,       p=0.561,     Q=0.89.
a(q) = 1+p²−2pq+2(Q−p) pos(p−q).
c₀(d)=max(d,2d−13.5).
cⱼ(d)=min(d,max(13.5,a(q)d))       (j>0).
```

Write a=a(q). For original degrees let fⱼ vanish at degrees zero and one and equal cⱼ otherwise. The two flags of a slot in Section 3 carry marks j,k. Put r=k/100.

```
fⱼ(d)+fₖ(d) ≥ (2−2qr)b(d).                                      (6)
```

For positive marks 0<a≤1. When both are positive, half the difference between the sum of slopes and 2−2qr is

```
(q−p)(r−p)+(Q−p)[pos(p−q)+pos(p−r)] ≥ 0.
```

Only a negative product needs compensation, and then the larger normalized mark is at most Q. With a zero mark, the excess above 13.5 covers the entire discount at the other end.

# 14  Projection after peeling

Work in a reindexed grid. Give the surviving flags nonnegative integer weights. At each cell sort weights of flags having that first cell in decreasing order. Let Xk be the kth value, padded by zero. Let Yk indicate at least k occurrences as a second cell.

The source first cell of a directed flag edge meets the target second cell. A source flag and target row determine the target flag by the two crossed matchings, and conversely. Records over one directed H edge thus form a matching. Deleting vertices preserves this property.

Write L for the weighted current degree sum, t for the sum of squared weights and u for total weight. A target cell with k available positions uses at most the top k source weights.

```
L ≤ Σk Xkᵀ H Yk,      Σk ‖Xk‖²=t,       Σk ‖Yk‖²=n.
D = Σk (Σ Xk)(Σ Yk) ≤ yu ≤ nu,          y = Σ Y₁.           (7)
```

Here y counts distinct second cells. We keep this sharper upper bound near order 144.

# 15  An integer residual

Put M=2H+I. Write J₀ for all ones, R and C for whole-row and whole-column summation including the cell. Section 9 gives

```
H² + H + R + C = 56I + J₀,       M² = 225I + 4(J₀−R−C).
A = 98M−3J₀,          XᵀAY ≤ 735(‖X‖²/r+r‖Y‖²).
```

Since R and C are positive semidefinite, M has norm at most 15 on zero-sum vectors. On constants its eigenvalue is 111. Thus A has norm at most 1470. For any r>0 use (7) and drop a nonnegative diagonal term to get

```
L ≤ (15/4)(t/r+rn) + 3D/196.                                 (8)
```

Write X,Y for the first layer and a=ΣX, y=ΣY. Put v=MY−15X. At a cell with X=Y=0 the residual is even. The only integer violating v²≥10v−24 is 5. Thus pointwise

```
v² ≥ 10v−24−X−Y.
```

Sum using Σv=111y−15a and expand the square. Each of the two sums of squared line totals is at least y²/56. This yields

```
S = 3136 [10(111y−15a)−24×3136−a−y] −12096y²+2880ay.
960 [735(‖X‖²+‖Y‖²)−XᵀAY] ≥ S.                               (9)
```

# 16  Charge of one subgraph

Let n be the subgraph order, C the sum of cⱼ at current degrees and Rₙ=3n/196. For mark zero double the weight of the h flags of degree at least 14, leaving others at one. Then C=L−13.5h, t=n+3h, u=n+h. With D replaced by nu in (8), the bound is affine in h. Test zero and n.

```
C/n ≤ max(Rₙ+3.75(r+1/r), 2Rₙ+3.75(r+4/r)−13.5).            (10)
```

For a positive mark put unit weight only on the h flags with ad>13.5. Then t=u=h and C≤13.5(n−h)+aL. The same argument gives

```
C/n ≤ max(13.5+3.75ar, a(Rₙ+3.75(r+1/r))).                   (11)
```

Here r denotes an adjustable positive scale. Both formulas use n>0. The empty graph costs zero. For a positive mark the degree cap of 54 also gives a per-flag bound of max(13.5,54a).

# 17  Integer data near 144

For n≤400 choose zero. Use this stricter estimate for both policies.

```
C ≤ 1381+24 max(n−144,0).                                     (12)
```

For 1 to 142 and 146 to 400 set r=1 in (10). After multiplying by n the two quadratics are convex. Test both endpoints of each interval.

## Three critical orders

At 143, 144 and 145 use (8) with r=6/5 if h≥18. The coefficient of h is negative, so substitute 18. For h≤17 use (9) on the first layer and r=1 elsewhere.

```
196C ≤ 1470n−441h+3y(n+h)−max(S,0)/960.
```

For y≤136 use this cap and drop the last term. Otherwise S decreases in a, so use a≤162. Drop the combined nonpositive h term and replace max(S,0) by S. The right side is convex in y. Testing 137 and 145 proves (12).

# 18  Two rational tables

Include the cost of using a mark and call the result Z. The companion file bands.csv provides all 73 rational certificates. Use A for a whole retained graph and B also for single components. For n≥401 the bounds are

```
Z = C+23072q².
A      Z ≤ 25.7n−2319.8.
B      Z ≤ 24n−2075+1311 [627≤n≤1830].                       (13)
```

Each row lists the policy, endpoints, mark and scale numerator and denominator. Multiply (10) or (11) by n, add the mark cost and subtract the target. Each branch is convex quadratic or affine. Test both ends. The B intervals split after 626 and 1830 to avoid jumps.

```
A    401…678    j=0, r=2.       n≥3954    j=96, C/n≤15.66.
B    401…699    j=0, r=2.       n≥3124    j=89, C/n≤17.071614.
```

A blank upper endpoint and zero numerator signal use of the degree cap. The two tails hold at their initial orders and have sufficiently small slopes. Lean verifies each bound. A second implementation checks each finite order with rationals.

# 19  Paying once per chart

For policy B peel at degree at most eight while above 144 vertices. Stop at 144 or when no such vertex remains. Write n for the residual order. Above 144 it is the full 9-core. Let I indicate membership in N. We claim

```
Z ≤ 1381 + 24 max(n−144,0) + 1311I.                           (14)
```

For n≤626 apply (12) and (13) to the whole graph. For n≥627 with all components of order at most 626, use zero throughout with scale two. By (10) the cost per flag is at most 20.67 and 3.33×627>2075.

Otherwise choose the B mark at the largest order r. One largest component pays the mark cost. Use the same mark and scale on every other component, paying at most 24 per flag. The bounds per flag in (10) and (11) are nondecreasing in order and at most 24 at each upper endpoint and in the tail.

The remaining case is 627≤r≤1830 but I=0. Switch the entire chart to j=39. Components of order at least 627 pay at most their degree sums, averaging at most 15. Smaller ones cost at most the zero-mark price. The saving of 9×627 on the largest alone exceeds 2075+23072×0.39².

# 20  Original degrees and reuse

Isolates and single-edge components have zero original cost. In the retained graph take d at deletion or at stopping for survivors. If t neighbours were already lost, the original degree is d+t. Slopes of cⱼ lie between zero and two, and cⱼ(d)≤d at deletion. Each removed edge counts once in d at its earlier endpoint and once in t at its other end. Thus the original charge F satisfies

```
F ≤ C+3E,        E ≤ 8 [max(m−144,0)−max(n−144,0)].
```

Policy A has no peeling and E=0. In grid za write qᵢ and r(A) for the normalized marks of Section 3 and U,V for their respective sums of squares. Take amounts v from B(x) in sequence, stopping at total 3136 or exhaustion. By (1) and Cauchy,

```
3136−4p(za) ≤ Σv ≤ 3136.      Σv² ≤ 54×3136 < 412².
2 Σ v qᵢ r(A) ≤ 824 √(UV) ≤ 412(U+V).
```

Every row-column pair occurs once. Sum (6) over the grid, replacing B(x) by v since the coefficient is nonnegative. Write D for the two-sided original charge in the grid.

```
6272 ≤ 8p(za)+D+412(U+V).                                     (15)
```

# 21  Two global inequalities

Each copy has 15 edges. Section 3 counts each flag once. For fixed (i,z), the old edge za uses any of the 56 other neighbours a of z. Thus 412×56=23072 accounts exactly for the mark term of (15) inside Z.

```
6272 × 92625 ≤ 120P + Σ(Z+3E).
6272 × 92625 − 1381 × 185250 = 325113750.
```

Apply (12) and (13) to A. For B apply (14). Each deletion reduces excess by one and the allowance of 24 per unit covers 3E. This gives

```
1200P + 257W ≥ 3251137500.                                    (16)
120P + 24W + 1311N ≥ 325113750.                               (17)
```

If W≤12,650,340 then P≥1. The figure compares sufficient cutoffs on W in four studies. For W≤7,143,499, (16) gives P≥1,179,382.

# 22  What zero copies would require

When N=0, W≤13,546,406 suffices for positivity. If also W≤13 million then P≥109,282. This allows nonempty 9-cores and even components larger than 1830.

## Using both inequalities in reverse

Assume P=0 and W≤13 million. By (16) and (17),

```
W ≥ 12650341.       N ≥ ceil(13113750/1311) = 10003.
```

Thus at least 5002 unoriented bases and 176 distinct roots occur. Choose one witnessing component per qualifying chart. It has at least 4703 edges. Every one must fail the test of Section 5.

```
10003 × 4703 = 47044109.
ceil(47044109/54) = 871188.     ceil(871188/6) = 145198.
```

One rooted edge occurs for at most 54 anchors. Even on a negative test, z must avoid x,r and ρ(k), since the first cells cannot share a column. Removing the sixfold root multiplicity of Section 6 leaves at least 145,198 distinct nonterminal hexagons witnessed by these components.

# 23  Verification and open questions

P862.lean checks 160 theorems in Lean 4.19.0 with Std, including reused lemmas and interval certificates. Sphere.checkRows verifies the three-flag pattern given second-sphere matching and common-neighbour data. The support lemmas derive 117. The components theorem handles shared marks. The globalBound theorem takes grid data, deletion records, budgets and incidence identities as inputs.

The construction of those inputs, ten-vertex identification, multiplicities, ten-row rigidity, projection sorting and assembly of the budgets on actual charts are paper proofs. There is no end-to-end Lean derivation from the host axioms.

An independent program checks all finite orders, 327,415 mark and degree combinations and 60 and 31,500 rooted edges in the Moore graphs of degrees three and seven. All tests on those two graphs are positive.

The cap W≤23,937,264,000 from Study 860 remains far too high. Can the pooled core flags force a positive term in (2)? We have not ruled out simultaneous failure of the tests or settled existence of the host.
