# Survival of paired edges in 9-cores

*Forbidden row pairs and conditional Petersen counts*

Zijia Zhang  ·  2026-12-31  ·  Working paper, not peer reviewed

Research, writing and formalization assisted by ChatGPT.

Assume a simple strongly regular graph with parameters (3250,57,0,1). Count Petersen copies P by vertex set. Retain the excess W of Study 863. We prove

```
2400P + 447W ≥ 6,491,160,000.
W ≤ 14,521,610    ⇒    P ≥ 1.
```

For W≤14,250,000 we obtain P≥50,588 even with unrestricted 9-core sizes. Whether the actual W is small enough remains open.

## When the other occurrence is lost

At a fixed flag and anchor, different core edges have different companion anchors. Even a lost mate forbids both directions of one row pair. Failure of the remaining graph to have a spanning 2-regular subgraph forces a Petersen copy.

# 1  What changes with the anchor

Each oriented edge (i,z) gives a chart G(i,z) with root i and anchor z. Remove isolates and single-edge components. Let m count the remaining vertices, including the leaves of other components.

```
W = Σ max(m−144,0).
```

Sum over all 185,250 orientations. Iteratively deleting vertices of current degree below k gives the k-core. Every subgraph of minimum degree at least k survives, so the final induced graph is independent of the order.

## Two counts to keep separate

Sections 4–12 track one rooted edge across anchors. Sections 13–25 improve the coefficient of W using two readings of one old slot. These two pairings are defined in Sections 6 and 3 respectively.

Sections 2–6 recall the constructions of Studies 858 and 863. Section 26 combines the counts to give quantitative conditions for survival on both sides.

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

# 4  A permutation at one flag

Fix a root i. Its 57 neighbours are rows. Each child at distance two has a unique row, and different rows have a perfect matching between their children. Write μ for the unique common neighbour of distinct nonadjacent vertices. For a flag F=(u,v) of row x put, on the other 56 rows r,

```
Uᵣ=μ(u,r),    Vᵣ=μ(v,r),    Fᵣ=(Vᵣ,Uᵣ).
σ(r)=s   ⇔   Vᵣ ∼ Uₛ.
```

The two neighbourhoods of u and v, after removing x, are perfectly matched. Indeed Vᵣ is nonadjacent to u and their unique common neighbour cannot be x. The converse is identical. There are no within-row edges, so σ is a derangement. Reversing F gives its inverse.

Both dashed edges are present precisely when r and s form a two-cycle.

# 5  From two-cycles to copies

Use all 57 rows, joining two flags when each first coordinate meets the opposite second coordinate. This gives the rooted graph Dᵢ containing each G(i,z). The only neighbour of F in row r is Fᵣ. Hence

```
Fᵣ ∼ Fₛ   ⇔   σ(r)=s  ∧  σ(s)=r.
```

The six children of the three flags make a hexagon. Adding the three rows and the root gives a Petersen graph, with explicit labels in Study 862, Section 5. Conversely a copy through i leaves a hexagon after removing i and its three neighbours. The two orders of the first child pair determine two crossed triangles.

Each triangle has three choices of F and each copy has ten roots. Let c(F) be the number of two-cycles of σ.

```
Σᵢ Σ(F in Dᵢ) c(F) = 60P.                                      (2)
```

This recovers the row test. The rows of μ(u,Vᵣ) and μ(v,Uᵣ) are the image and inverse image of r. Equality is precisely a two-cycle.

# 6  Pairing the appearances of an edge

Fix FFᵣ and put p=Vᵣ, k=μ(u,p). Let h be the row of k. The anchors x,r each remove one flag row, and h puts the first cells in one column. There are 54 other rows. Write a(z)=μ(u,z) and j(z)=μ(p,z) and define

```
π(z)=s   ⇔   a(z) ∼ j(s).
```

The neighbourhoods of u,p are perfectly matched after removing k. Two pairs are x with v and Uᵣ with r. Removing them gives exactly π. Within-row independence makes π fixed-point free.

The square test in Section 3 requires an intermediate row s where u meets cell (s,j(z)) and p meets cell (s,a(z)). Equivalently j(z) meets a(s) and a(z) meets j(s). Thus

```
FFᵣ in G(i,z)   ⇔   π²(z)=z.                                  (3)
```

One can also exchange z and s directly. If a(s)=j(s), this point forms a triangle with u and a(z). Moreover a(s) is the unique common neighbour of u and j(z), determining s uniquely.

The full-chart multiplicity is even. Paired appearances need not both survive in the 9-cores. Every observed core edge has a mate at least in the original chart.

# 7  One surviving side forbids both directions

Fix i and F=(u,v). On the other 56 rows form a simple graph Hᶠ. Include zt when an edge through F has paired occurrences at z,t and at least one occurrence survives in its 9-core.

Given z,t put a=U(z) and c=U(t). Then b=j(z) is the unique neighbour of c in row z, and d=j(t) that of a in row t. As b and d have different rows, they determine p as their unique common neighbour. The row r of p determines Fᵣ. Different edges at F in a single chart therefore have different companion anchors.

```
zt ∈ Hᶠ    ⇒    σ(z)≠t    ∧    σ(t)≠z.                       (4)
```

If σ(z)=t then V(z) meets c, so V(z)=b. Now v,p,b form a triangle. Interchanging z,t rules out the other direction. Dashed lines indicate the two cross edges.

# 8  Forcing a copy from the remaining pairs

Write Rᶠ for the complement of Hᶠ on 56 rows. All permutation arcs lie in Rᶠ. One may also delete pairs forbidden in both directions by Section 6 of Study 863. The conclusions in this section apply before and after these deletions.

If a row has only one neighbour left, that neighbour must be both its image and preimage. More generally, ignoring directions but retaining multiplicities gives a spanning 2-regular multigraph. Its doubled edges are exactly the two-cycles.

## A test independent of W

If Rᶠ has no simple spanning 2-regular subgraph, then c(F)>0 and P>0. Section 9 quantifies the test. A search that fails to find such a subgraph is insufficient to certify its absence.

# 9  Odd components and the two-cycle count

Take disjoint sets S,T in Rᶠ and let U be the remaining rows. For each component C induced on U, let gᶜ count edges to T. Let q count the components with odd gᶜ and let e(T) count the edges inside T. Define

```
δ = max(0, q + 2 card(T) − 2 card(S) − 2e(T) − Σ gᶜ).
δ ≤ 2c(F).                Σᵢ Σ(F in Dᵢ) δ ≤ 120P.             (5)
```

In the permutation multigraph count edges from C to S,T with multiplicity as aᶜ,bᶜ. Let dᶜ count doubled pairs to T. The degree sum gives even aᶜ+bᶜ, and bᶜ≤gᶜ+dᶜ. The right side below is nonnegative and has the required parity.

```
gᶜ mod 2 ≤ aᶜ + gᶜ − bᶜ + 2dᶜ.
```

Sum and use the degree totals of S and T. Edges between S and T cancel. Drop the negative internal term of S. Each internal edge of T in excess of e(T) uses another two-cycle. This proves the first bound. Choose S,T independently for each flag and apply (2).

# 10  A test beyond minimum degree two

This is a row-graph example only. Take three disjoint cycles of lengths 17, 18 and 20. Add a vertex t with one edge to each cycle. The graph has 56 vertices, 58 edges and minimum degree two.

Take S empty and T consisting only of t. Each remaining component has exactly one edge to t. By (5),

```
δ = 3 + 2 − 3 = 2.               c(F) ≥ 1.
```

Neither the degree-one test nor counting fewer than 56 edges detects this obstruction. No realization of this example in a Moore graph is asserted.

# 11  Charging lost mates

Across all roots and anchors let K₉ sum the orders of the 9-cores and Q sum their edge counts. Let N count distinct rooted flags appearing in at least one core. Let B count pairs with both occurrences in the cores, once per pair.

```
Q − 2B ≤ 8(56N−K₉).           Q − 2B ≤ 27E₀.                 (6)
```

The left side counts pairs with one surviving occurrence. In the chart of the lost mate, peel from the full chart and charge the edge to the first endpoint deleted. At most eight incident edges remain then. This rooted flag survives at the other anchor, so belongs to the N counted flags. Each flag has 56 possible anchors. Only deleted positions can be charged. An edge is charged at most once.

E₀ counts distinct rooted edges seen in a core. Each has at most 54 eligible anchors, hence at most 27 pairs. This gives the second bound.

# 12  Combining survival and exclusions

For each rooted flag let s count its live anchors and u the edges of Hᶠ. Every witnessed pair touches at least one of the s anchors. There are s(111−s)/2 possible pairs touching them.

The permutation multigraph has degree sum 2s on these anchors. It uses at least s−c(F) distinct pairs touching them, all excluded from the witnessed pairs by (4). Hence

```
2u ≤ 109s−s²+2c(F).
```

A pair with a live side gives one witness at each of its two flags. Uniqueness in Section 7 prevents repetitions at a flag. Thus Σu=2(Q−B). A double survivor also consumes a live anchor pair at each flag.

```
4(Q−B) + Σs² ≤ 109K₉ + 120P.                                 (7)
4B + K₉ ≤ Σs².
```

For example, suppose a flag is live at all 56 anchors with more than 1,484 incident edge appearances in the cores. Then a double survivor or a Petersen copy is forced.

# 13  Grouping by first cell

We use the grouped projection of Study 863 with new weights and an integer estimate. In each chart, repeatedly delete a vertex of current degree at most seven while the retained order exceeds 144. Stop at 144 or when no deletion is possible. Write n for the residual order and E for the number of edges removed. Above 144 the residual graph is the 8-core.

```
E ≤ 7 [max(m−144,0)−max(n−144,0)].
```

Group residual flags with the same first cell. By Section 3, fixing that cell in a chart determines the old edge, its start and the partner chart. The opposite first cell is also fixed. Before peeling the two groups correspond slot by slot.

## The gain from grouping

Give a common weight to selected flags of a group and zero to all other flags. Squared weights still count every flag, while the mass term of the projection estimate needs just one maximum per group. Sections 14–16 prove this distinction.

# 14  Matchings and layer sums

Let H denote cell adjacency in the new grid. Give residual flags nonnegative weights. Let L be the weighted current degree sum and t the sum of squared weights. Sort weights at each first cell in decreasing order. Let Xₖ record the kth weight, padded by zero. Let Yₖ indicate at least k appearances as second cell.

Project each directed flag edge from the first cell of its source to the second cell of its target. Over a fixed directed cell edge a source flag and target row determine at most one target flag, and conversely. This is a matching. With k available targets the total matched source weight is at most the sum of the top k entries at the source cell.

```
L ≤ Σₖ Xₖᵀ H Yₖ.           Σₖ ‖Xₖ‖²=t.        Σₖ ‖Yₖ‖²=n.
D = Σₖ (Σ Xₖ)(Σ Yₖ) ≤ n S,              S = Σ X₁.               (8)
```

Each Xₖ has mass at most S, and all the Yₖ together have mass exactly n. This proves the last step.

# 15  A quadratic estimate

Let R,C sum along whole rows and columns, including the cell, and J₀ be the all-ones matrix. Distinct cells in the same row or column, or adjacent, have no common neighbour inside the grid. Other distinct pairs have one. Thus

```
H²+H+R+C=56I+J₀.          M=2H+I.
M²=225I+4(J₀−R−C).        A=98M−3J₀.
```

On the zero-sum space M has norm at most 15 by positive semidefiniteness of R,C. Constants have eigenvalue 111 for M. Hence A has norm at most 1470. For any scale r>0,

```
XᵀAY ≤ 735 (‖X‖²/r + r‖Y‖²).
```

Apply this to the layers in Section 14. Nonnegativity permits dropping a diagonal subtraction. Write Rₙ=3n/196 to obtain

```
L ≤ 3.75(t/r + rn) + 3D/196.
L ≤ αt + 225n/(16α) + Rₙ S,        α=3.75/r.                 (9)
```

# 16  A term paid once per group

Select k flags of one group with current degree sum D₀ and common weight w. Put T=12. By (9), a bound on each group of the following form gives a bound on the whole chart.

```
group allowance = kT + wD₀ − αkw² − wRₙ.
total allowance ≤ nT + 225n/(16α).                             (10)
```

Here k≥1. Unselected flags receive zero weight and a separate allowance T each. Empty selections carry no wRₙ term. When αw²≤T the first line of (10) is at least

```
T + w(D₀−Rₙ) − αw².                                           (11)
```

## A numerical example

At n=800 take three flags of one cell with w=1 and α=4. Replacing total weight by S reduces the Rₙ term by 2Rₙ, about 24.49, in this group alone. The square term still appears three times.

# 17  Slot charges for small orders

A chart may use mark zero instead of the positive mark in the table. For current degree d pay c₀(d). Give weight two to the h flags of degree at least 13 and weight one to the rest.

```
c₀(d)=max(d,2d−12).                  C₀=Σ c₀(d)=L−12h.
n ≤ 511        ⇒    C₀ ≤ 1384 + 22.2 max(n−144,0).
n ≤ 515        ⇒    C₀ ≤ 1384 + 22.35 max(n−144,0).           (12)
```

Use S≤n+h and t=n+3h. The resulting bound from (9) is affine in h. Its endpoints give two quadratics after multiplying by n. Empty charts cost zero.

```
C₀/n ≤ max(Rₙ+3.75(r+1/r), 2Rₙ+3.75(r+4/r)−12).
```

Use r=19/16 on 1–141 and 148–400. Use r=2 on 401–511 and 512–515. Check the two endpoints of each interval by convexity. The six remaining orders need an integer refinement.

# 18  A first-layer residual modulo 38

For 142≤n≤147 take the first layer X,Y, with a=ΣX and y=ΣY. Put v=19MY−240X, with M=2H+I. At X=Y=0 the value of v is a multiple of 38, outside the open interval from 76 to 114. Elsewhere use (v−95)²≥0. Pointwise,

```
v² ≥ 190v−8664−361(X+Y).
Z = 3136[190(2109y−240a)−8664×3136−361(a+y)]
       −12096×361y² + 2880×304ay.
```

Expand the square using the identity for M² in Section 15. In each direction the line totals of Y have sum of squares at least y²/56. Substitution in the squared residual gives

```
960[735(256‖X‖²+361‖Y‖²)−304 XᵀAY] ≥ Z.
```

The left side is also nonnegative. The factor 304 is the product of the scales 16 and 19. The same quadratic estimate applies to later layers without the integer correction.

# 19  The six critical orders

Retain D≤y(n+h) since each Y layer has mass at most y and total X mass is n+h. Summing at r=19/16 gives

```
304×196 L ≤ 735[256(n+3h)+361n]
                      +912y(n+h) − max(0,Z)/960.                (13)
```

For y≤130 drop the residual and use 130 as a cap. The coefficient of h after subtracting 12h is negative, so h=0 suffices.

For y≥131 replace the maximum by Z. Since 2880×304y is less than 3136×45961, Z decreases in a. Substitute a=n+h. Both terms in yh cancel, and the coefficient of h in the bound for C₀ remains negative.

For each n the remaining convex quadratic in y needs only 131 and n. This proves (12). At n=144 the two branches give bounds below 1382.52 and 1383.19. The independent program checks 127,039 triples n,h,y.

# 20  A rational table for both sides

For n≥516 use prices.csv. The first two columns are interval endpoints. Divide the next two by 1000 and 10 to obtain mark M and coefficient α. Divide the final 27 by 20 to obtain w at each even total b=2,4,…,54. Let H be the upper endpoint.

```
g(b)=12+w(b−3H/196)−αw².                g(0)=0.
0≤w≤2,     αw²≤12,     g(b)≥0.
max(2b−g(b)−g′(b),0)² ≤ 4bMM′.                              (14)
```

The unbounded interval starts at 2214, with H recorded as zero and all weights zero. The last bound holds for every two rows, including identical ones. There are 37²×27=36,963 ordered tests.

Allow the amount in (10) plus 3136M. Checking the lower endpoint and slope in each band suffices. The minimum slack is 19/2250.

```
n[12+225/(16α)] + 3136M ≤ 1384+s(n−144).
s=22.35   (516≤n≤1000),       s=22.2   (n≥1001).              (15)
```

# 21  Which charts require the larger rate

Let 512≤n≤1000. The residual graph is the 8-core. Let D be its degree sum and Lₕ the sum for the h flags of degree at least 13. Assuming D≤16n−1124 gives

```
C₀ = D+Lₕ−12h ≤ 2D−8n−4h ≤ 24n−2248−4h.
```

If C₀>22.2n−1812.8 then 20h<9n−2176. Give weight one to these h flags and zero to all others. Use r=7/12 in (9) to obtain

```
C₀ ≤ 16n−1124 + 3.75rn + (3.75/r + 3n/196 − 12)h.
```

The coefficient of h is 3(n−364)/196 and positive. Substitute the upper bound on h and subtract the target. The resulting convex quadratic is below −1090 and −2 at 512 and 1000 respectively, a contradiction.

Thus we need to allow 22.35 only in the following set. Write n₈ and D₈ for the order and degree sum of the full 8-core.

```
A₈ = { G ∣ 512≤n₈≤1000  ∧  D₈>16n₈−1124 }.
J = Σ(G in A₈) (n₈−144).           J ≤ min(W,856 card(A₈)).
```

# 22  The size of one 9-core component

For a chart in A₈ continue deleting vertices of degree at most eight. Each step reduces the degree sum by at most 16. If order 338 could be reached, (9) with unit weights and r=1 would give

```
D₃₃₈ ≤ (7.5+1014/196) × 338 ≤ 16×338−1124.
```

This contradicts the strict bound on D₈. The process must instead stop earlier at a 9-core of order k≥339 with e edges, where

```
2e > 16k−1124.                e ≥ 2151.                         (16)
```

If all components had order at most 338, summing the same unit-weight estimate separately over components would give 2e≤2484k/196≤16k−1124, again impossible. Some component has at least 339 flags.

The size conclusion concerns one component. The edge count concerns the entire core. Both use membership in A₈ and impose no such requirement on cores in other charts.

# 23  Deletions and shared survivors

Fix an old start. Loads zero and one create no demand. For each other slot there is a flag in each retained chart. Let d be its degree at deletion or stopping and t the number of neighbours already lost. Its old load is d+t. Allow 2t extra on every flag.

A deleted endpoint additionally pays d. Since d≤7, d+2t covers both b and 2b−T, where b is the original even part. Its mate can pay at least min(b,T). Thus a slot with any deletion receives the full 2b.

A surviving zero-mark flag can pay c₀(d)+2t≥max(b,2b−T). An unselected positive-mark survivor has T available. Thus any pair involving a zero mark can also be paid in full.

Select only slots of positive b with two survivors and two positive marks. Use their total b₀ on both sides. As w≤2, adding the selected flags’ 2t to (11) pays g(b₀), since b₀≤Σ(d+t). Only the deficit of (14) remains.

# 24  Total deficit over an old grid

Return to the old edge za. Use Bₓ for the full even mass of Section 2. Thus the selected b₀ of Section 23 is at most Bₓ. Denote row and column marks by Mᵢ and M′(A) with sums X,Y. Write F for all payments in this grid excluding mark costs.

By (14) and Cauchy, using each row-column pair once,

```
m₀=Σ Bₓ ≥ 3136−4p(za),       G=X+Y.
2m₀−F ≤ 2 Σ √(Bₓ Mᵢ M′(A)) ≤ 2√(m₀XY) ≤ G√m₀.
```

If G≥112 then 56G suffices alone. Otherwise use √m₀≤56 for m₀≤3136. Above 3136 use

```
2m₀−G√m₀−(6272−56G)=(√m₀−56)(2√m₀+112−G) ≥ 0.
6272 ≤ F+8p(za)+56G.                                          (17)
```

This does not assume that actual even mass is close to minimum demand. Each chart serves as a label 56 times, accounting for exactly 3136M per chart.

# 25  Where the global bound is positive

Use zero for n≤511 or for 512≤n≤1000 with D≤16n−1124. Of the remaining charts, use zero through 515 and the table from 516. Each removed edge costs one at its earlier end and two at the later end. Put w=max(m−144,0), v=max(n−144,0) and j=v on A₈, zero elsewhere.

```
1384+22.2v+0.15j+3E ≤ 1384+22.2w+0.15j.
```

Sum (17). Each flag is counted once and each copy has 15 edges. Evaluating 20(6272×92625−1384×185250) gives

```
6491160000 ≤ 2400P+444W+3J ≤ 2400P+447W.                  (18)
W ≤ 14250000   ⇒   P ≥ 50588.
W ≤ 14500000   ⇒   P ≥ 4025.
W ≤ 14521610   ⇒   P ≥ 1.
```

The figure compares sufficient cutoffs for W. Only the last row requires J=0.

# 26  How many pairs must survive together

Let C count charts in A₈. Sections 21–22 and (6) give the following relations without assuming P=0.

```
J ≤ 856C,       K₉ ≥ 339C,       Q ≥ 2151C.
4863C ≤ Q+8K₉ ≤ 448N+2B.
31566511080000 ≤ 11671200P+2159172W+1150464N+5136B.       (19)
```

For the last line multiply (18) by 4863 and eliminate J. The counts N and B cover all charts since a mate may lie outside A₈.

## A test in the zero-copy case

If P=0 and W≤14,550,000 then J≥10,320,000 and C≥12,057. Thus K₉≥4,087,323 and Q≥25,934,607. In particular,

```
448N+2B ≥ 58633191.        27E₀+2B ≥ 25934607.
B=0    ⇒    N≥130878   ∧   E₀≥960541.
N≤100000    ⇒    B≥6916596.
```

The first line measures how far losses must spread. Double survival alone does not guarantee a two-cycle. The distribution of pairs in Sections 7–9 still matters.

# 27  Verification and the remaining question

P864.lean has 97 theorems. Sphere.nonarc and Sphere.forceByMates derive exclusions and forced completion from child adjacency. Other proofs cover peeling endpoints, parity, the scaled residual, rational table, density and the deductions of (18) and (19) with explicit counting inputs.

Constructing records from the host, ordering projection layers, identifying copy counts and assigning actual charges remain manuscript arguments. Independent tests include 497,664 five-row cases and 120 simulated paired peelings. Small examples do not establish existence at degree 57.

It remains to force an obstruction for some flag or obtain a strong enough global upper bound. The cap W≤23,937,264,000 from Study 860 remains too large.

## References and attribution

Section 9 uses the odd-component expression from the classical 2-factor criterion and proves the needed multiplicity bound directly. See W. T. Tutte, The Factors of Graphs, Canadian Journal of Mathematics 4 (1952), doi.org/10.4153/CJM-1952-028-2. See also Studies 857, 858, 860, 862 and 863 in this repository.
