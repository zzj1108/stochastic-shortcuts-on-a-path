# Cores across anchors and Petersen counts

*Row permutations, shared starts and the size of 9-cores*

Zijia Zhang  ·  2026-12-31  ·  Working paper, not peer reviewed

Research, writing and formalization assisted by ChatGPT.

Assume a simple strongly regular graph with parameters (3250,57,0,1). Let P count Petersen vertex sets and retain W from Study 858. We prove

```
120P + 23W ≥ 325,113,750.
240P + 45W + J ≥ 650,227,500.
```

J counts excess only in oriented charts with a 9-core component of at least 311 flags and the size conditions of Section 1. The cutoff W≤14,135,380 suffices for positivity. If P=0 and W≤14,250,000 then at least 6,026 such charts are required.

## Two independent tools

Chart appearances of a fixed rooted edge come in natural pairs. Pooling core records also forbids entries of a row permutation, giving a direct completion test. The coefficient 23 comes separately from charging loads at a shared start together. The needed upper bound on W remains open.

# 1  Counting conventions

Each orientation of an edge gives a chart G as in Section 3. Remove isolates and components consisting of a single edge. Keep all vertices of other components. Write m for the retained order, n₈ for the full 8-core order and r₉ for the largest 9-core component order, zero for an empty core.

Peel vertices of current degree below k to obtain the k-core. Every subgraph of minimum degree at least k survives. This proves order independence. Sum over all 185,250 orientations.

```
W = Σ max(m−144,0).
A = { G  ∣  582≤n₈≤1634   ∧   r₉≥311 }.
J = Σ(G in A) (n₈−144).             0 ≤ J ≤ W.
```

A chart with several large components contributes only once. The second main inequality and J≤W imply the first. The local tests of Sections 4–7 do not require a value for W.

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

# 6  Excluding entries across anchors

Let E(r) be the set of anchors z for which FFᵣ occurs in the 9-core of G(i,z). Reverse both flags to obtain E′(r) by the same rule. At z=σ(r), the first cells u and Vᵣ lie in one column, violating Section 3. Thus σ(r) is outside E(r) and by reversal its inverse image at r is outside E′(r).

Keep the candidate arc from r to s exactly under these three conditions.

```
r≠s,     s ∉ E(r),     r ∉ E′(s).
```

Choose any row set T. Let m(T) count unordered pairs in T retaining at least one direction. At least 2 card(T)−56 permutation arcs stay inside T. Each pair carries at most one unless it is a two-cycle. Thus

```
c(F) ≥ max(0, 2 card(T)−56−m(T)).                            (3)
```

Choose T separately for each flag and sum the right side divided by 60 to bound P. Two rows forced to point to each other already give a copy. Partial core records are valid and may exclude fewer entries.

More generally, fix r. If every pair of distinct eligible rows z,t has either r to z or t to r excluded, the image and preimage of r must coincide. Only observed core edges are needed to exclude arcs.

# 7  Pairing the appearances of an edge

Fix FFᵣ and put p=Vᵣ, k=μ(u,p). Let h be the row of k. The anchors x,r each remove one flag row, and h puts the first cells in one column. There are 54 other rows. Write a(z)=μ(u,z) and j(z)=μ(p,z) and define

```
π(z)=s   ⇔   a(z) ∼ j(s).
```

The neighbourhoods of u,p are perfectly matched after removing k. Two pairs are x with v and Uᵣ with r. Removing them gives exactly π. Within-row independence makes π fixed-point free.

The square test in Section 3 requires an intermediate row s where u meets cell (s,j(z)) and p meets cell (s,a(z)). Equivalently j(z) meets a(s) and a(z) meets j(s). Thus

```
FFᵣ in G(i,z)   ⇔   π²(z)=z.                                  (4)
```

One can also exchange z and s directly. If a(s)=j(s), this point forms a triangle with u and a(z). Moreover a(s) is the unique common neighbour of u and j(z), determining s uniquely.

The full-chart multiplicity is even. Paired appearances need not both survive in the 9-cores. Every observed core edge has a mate at least in the original chart.

# 8  Grouping by first cell

For the global count, repeatedly delete a vertex of current degree at most seven while the retained order exceeds 144. Stop at 144 or when no deletion is possible. Write n for the residual order and E for the number of edges removed. Above 144 the residual graph is the 8-core.

```
E ≤ 7 [max(m−144,0)−max(n−144,0)].
```

Group residual flags with the same first cell. By Section 3, fixing that cell in a chart determines the old edge, its start and the partner chart. The opposite first cell is also fixed. Before peeling the two groups correspond slot by slot.

## The gain from grouping

Give a common weight to selected flags of a group and zero to all other flags. Squared weights still count every flag, while the mass term of the projection estimate needs just one maximum per group. Sections 9–11 prove this distinction.

# 9  Matchings and layer sums

Let H denote cell adjacency in the new grid. Give residual flags nonnegative weights. Let L be the weighted current degree sum and t the sum of squared weights. Sort weights at each first cell in decreasing order. Let Xₖ record the kth weight, padded by zero. Let Yₖ indicate at least k appearances as second cell.

Project each directed flag edge from the first cell of its source to the second cell of its target. Over a fixed directed cell edge a source flag and target row determine at most one target flag, and conversely. This is a matching. With k available targets the total matched source weight is at most the sum of the top k entries at the source cell.

```
L ≤ Σₖ Xₖᵀ H Yₖ.           Σₖ ‖Xₖ‖²=t.        Σₖ ‖Yₖ‖²=n.
D = Σₖ (Σ Xₖ)(Σ Yₖ) ≤ n S,              S = Σ X₁.               (5)
```

Each Xₖ has mass at most S, and all the Yₖ together have mass exactly n. This proves the last step.

# 10  A quadratic estimate

Let R,C sum along whole rows and columns, including the cell, and J₀ be the all-ones matrix. Distinct cells in the same row or column, or adjacent, have no common neighbour inside the grid. Other distinct pairs have one. Thus

```
H²+H+R+C=56I+J₀.          M=2H+I.
M²=225I+4(J₀−R−C).        A=98M−3J₀.
```

On the zero-sum space M has norm at most 15 by positive semidefiniteness of R,C. Constants have eigenvalue 111 for M. Hence A has norm at most 1470. For any scale r>0,

```
XᵀAY ≤ 735 (‖X‖²/r + r‖Y‖²).
```

Apply this to the layers in Section 9. Nonnegativity permits dropping a diagonal subtraction. Write Rₙ=3n/196 to obtain

```
L ≤ 3.75(t/r + rn) + 3D/196.
L ≤ αt + 225n/(16α) + Rₙ S,        α=3.75/r.                 (6)
```

# 11  A term paid once per group

Select k flags of one group with current degree sum D₀ and common weight w. Put T=13.5. By (6), a bound on each group of the following form gives a bound on the whole chart.

```
group allowance = kT + wD₀ − αkw² − wRₙ.
total allowance ≤ nT + 225n/(16α).                             (7)
```

Here k≥1. Unselected flags receive zero weight and a separate allowance T each. Empty selections carry no wRₙ term. When αw²≤T the first line of (7) is at least

```
T + w(D₀−Rₙ) − αw².                                           (8)
```

## A numerical example

At n=800 take three flags of one cell with w=1 and α=4. Replacing total weight by S reduces the Rₙ term by 2Rₙ, about 24.49, in this group alone. The square term still appears three times.

# 12  The unmarked charge

A residual chart may choose mark zero. Charge each flag by c₀(d) at its current degree d. Give weight two to the h flags of degree at least 14 and one to all others.

```
c₀(d)=max(d,2d−13.5).       C₀=Σ c₀(d)=L−13.5h.
```

Use S≤n+h and t=n+3h. The bound from Section 10 is affine in h. Test zero and n.

```
C₀/n ≤ max(Rₙ+3.75(r+1/r), 2Rₙ+3.75(r+4/r)−13.5).
```

Use r=1 for orders 1–142 and 146–400. Use r=2 for 401–581 and 582–596. After multiplication by n, test endpoints of each convex branch. Section 13 covers the three omitted orders. The empty graph costs zero.

```
n ≤ 581           C₀ ≤ 1381+22.5 max(n−144,0).
582 ≤ n ≤ 596     C₀ ≤ 1381+23(n−144).                       (9)
```

# 13  Orders 143, 144 and 145

Recheck the integer residual of Study 862 at the smaller coefficient 22.5. For h≥18 retain h in the affine bound of Section 12 and take r=6/5. Its coefficient is negative, so use 18.

For h≤17 write X,Y for the first layer and a=ΣX, y=ΣY. The residual v=MY−15X is even when X=Y=0. Only the integer 5 violates v²≥10v−24. Pointwise and then by summation,

```
v² ≥ 10v−24−X−Y.
Z = 3136[10(111y−15a)−24×3136−a−y]−12096y²+2880ay.
960[735(‖X‖²+‖Y‖²)−XᵀAY] ≥ Z.
```

Expand the square, use the identity for M² and bound each sum of squared line totals below by y²/56. Take r=1 on later layers and retain D≤y(n+h).

```
196C₀ ≤ 1470n−441h+3y(n+h)−max(Z,0)/960.
```

For y≤136 use that cap. Otherwise Z decreases in a. Use a≤162, replace the maximum by Z and drop the nonpositive combined h term. The convex quadratic in y suffices at 137 and 145 for (9).

# 14  Positive marks and 35 intervals

For n≥597 one may choose the positive mark in prices.csv. Divide column three by 1000 for M and column four by 10 for α. The next 27 columns give the numerators of w for even B=2,4,…,54. Divide by 20.

Write H for the upper endpoint. The last row has H=0 for the unbounded range starting at 2941, with all weights zero. Define its row charge g at B by

```
g(B)=T+w(B−3H/196)−αw².      g(0)=0.
0≤w≤2,       αw²≤T,       g(B)≥0.
```

At a common start in any old grid with two positive marks M,M′, every pair of table rows satisfies

```
max(2B−g(B)−g′(B),0)² ≤ 4BMM′.                                (10)
```

There are 35²×27=33,075 tests. For n=700 and B=20 the row has M=0.469, α=3.7, w=1.1 and H=777. The same weight works throughout the interval.

# 15  What the table buys

For a positive mark, add 3136M to the internal allowance of (7). The additional term will pay for cross-chart pairing in Section 19.

```
n[T+225/(16α)] + 3136M ≤ 1381+s(n−144).
s=23       (597≤n≤1634).        s=22.5       (n≥1635).           (11)
```

Both sides are affine in n. Test the lower endpoint and compare slopes in each interval. The table splits immediately after 1634. Its smallest slack is 227/82000, checked with rational arithmetic.

## Why zero remains useful

In the middle range, a modest degree sum allows a switch to zero, reducing 23 to 22.5. Only charts with additional density can require the larger coefficient.

# 16  Density in the middle range

Take 582≤n≤1634. Minimum residual degree is at least eight. Let D be the degree sum and L the degree carried by the h flags of degree at least 14. When D≤16n−1164 we claim C₀≤22.5n−1859.

```
C₀=D+L−13.5h ≤ 2D−8n−5.5h ≤ 24n−2328−5.5h.
```

Failure would imply 11h<3n−938. Put unit weight only on these h flags and take r=12/25 for a second estimate.

```
C₀ ≤ 16n−1164 + 3.75rn + (3.75/r+3n/196−13.5)h.
```

The coefficient of h is positive. Substitute its cap and subtract the target. The result is convex quadratic, with endpoint values below −1800 and −21 respectively. This is a contradiction.

Thus a need for the higher coefficient implies D>16n−1164. The next section turns this into a condition on an individual 9-core component.

# 17  Why the core must exceed 310

Continue peeling the 8-core at degree at most eight. If order 310 can be reached, use constant weights and r=1 from Section 10 on the last 310 vertices.

```
D₃₁₀ ≤ (7.5+930/196) × 310 ≤ 16×310−1164.
```

Each deletion decreases the degree sum by at most 16. With D>16n−1164 we must stop earlier at a 9-core of order t>310 and internal edge count e satisfying

```
2e>16t−1164,              e≥1907.                              (12)
```

If each component had order at most 310, applying the constant-weight estimate separately would give 2e≤(2400/196)t≤16t−1164, a contradiction. Some component contains at least 311 flags.

To retain (12), let A′ consist of middle-range charts with D>16n−1164. Let J′ sum n−144 over them. Then A′ is contained in A and J′≤J. The bound 1907 concerns the entire core.

# 18  Deletions and shared survivors

Fix an old start. Loads zero and one create no demand. For each other slot there is a flag in each retained chart. Let d be its degree at deletion or stopping and t the number of neighbours already lost. Its old load is d+t. Allow 2t extra on every flag.

A deleted endpoint additionally pays d. Since d≤7, d+2t covers both b and 2b−T, where b is the original even part. Its mate can pay at least min(b,T). Thus a slot with any deletion receives the full 2b.

A surviving zero-mark flag can pay c₀(d)+2t≥max(b,2b−T). An unselected positive-mark survivor has T available. Thus any pair involving a zero mark can also be paid in full.

Select only slots of positive b with two survivors and two positive marks. Use their total B on both sides. As w≤2, adding the selected flags’ 2t to (8) pays g(B), since B≤Σ(d+t). Only the deficit of (10) remains.

# 19  Total deficit over an old grid

Return to the old edge za. Use Bₓ for the full even mass of Section 2. Thus the selected B of Section 18 is at most Bₓ. Denote row and column marks by Mᵢ and M′(A) with sums X,Y. Write F for all payments in this grid excluding mark costs.

By (10) and Cauchy, using each row-column pair once,

```
m₀=Σ Bₓ ≥ 3136−4p(za),       G=X+Y.
2m₀−F ≤ 2 Σ √(Bₓ Mᵢ M′(A)) ≤ 2√(m₀XY) ≤ G√m₀.
```

If G≥112 then 56G suffices alone. Otherwise use √m₀≤56 for m₀≤3136. Above 3136 use

```
2m₀−G√m₀−(6272−56G)=(√m₀−56)(2√m₀+112−G) ≥ 0.
6272 ≤ F+8p(za)+56G.                                          (13)
```

This does not assume that actual even mass is close to minimum demand. Each chart serves as a label 56 times, accounting for exactly 3136M per chart.

# 20  The global inequalities

Select charges as in Sections 12–17. Use zero if n≤581 or if n lies in the middle range with D≤16n−1164. Of the remaining charts, use zero through 596 and the table from 597 on.

Each removed edge enters d at the earlier endpoint and t at the other, costing 3E in total. Put w=max(m−144,0), v=max(n−144,0) and j=v on A′, zero elsewhere. The chart total including its mark is bounded by

```
1381+22.5v+0.5j+3E ≤ 1381+22.5w+0.5j.
```

Sum (13), using each flag once and 15 edges per copy.

```
6272×92625−1381×185250=325113750.
650227500 ≤ 240P+45W+J′ ≤ 240P+45W+J.
325113750 ≤ 120P+23W.                                         (14)
```

In particular, if A is empty, W≤14,449,499 implies P≥1. Other sizes of 9-cores are allowed in this case.

# 21  Where the bound is positive

With the same definition of W, (14) yields

```
P ≥ max(0, ceil((325113750−23W)/120)).
W ≤ 7143499       ⇒   P ≥ 1340111.
W ≤ 13000000      ⇒   P ≥ 217615.
W ≤ 14135380      ⇒   P ≥ 1.
```

The previous sufficient cutoff was 12,650,340 in Study 862. The increase is 1,485,040. This excludes the zero-copy regime examined there under W≤13 million.

The chart shows the largest integer W for which each estimate guarantees positivity. The actual W remains unknown.

# 22  A conditional propagation bound

Suppose P=0 and W≤14,250,000. By (14) a qualifying chart contributes at most 1634−144=1490. Thus

```
J′ ≥ 650227500−45×14250000=8977500.
card(A′) ≥ ceil(8977500/1490)=6026.
```

At least 3013 unoriented bases and 106 roots occur. By (12) the full 9-cores in these charts supply at least the following number of edge appearances.

```
6026 × 1907 = 11491582.
```

By (4) they touch at least 5,745,791 pairs identified by a rooted edge and its two anchors. The mate may lie outside the core.

Each rooted edge appears at most 54 times and determines the hexagon (i,x,u,k,Vᵣ,r). Choosing a root on that hexagon recovers the unordered rooted edge. Thus the cores witness at least the following number of distinct hexagons, all nonterminal when P=0.

```
ceil(11491582/(54×6)) = 35468.
```

# 23  Scope and remaining problem

P863.lean uses Lean 4.19.0 with Std and has 87 theorem declarations. Sphere.uniqueMate and Sphere.forceFromCharts prove pairing and forced completion directly from child adjacency and row hypotheses. Separate proofs use permutations. Further proofs verify grouped and deletion charges, interval and pair certificates, the density test, grid summation and (14) from the stated accounts.

The construction from the host, the identification of the permutations with flag edges, sorting, peeling order and assignment of costs to actual charts remain manuscript arguments. There is no end-to-end Lean proof from the strongly regular graph axioms.

Independent rational checks accompany tests on 60 and 31,500 rooted edges of the Moore graphs of degrees three and seven. Neither has any full-chart appearances, so 400 synthetic permutation pairs test the combinatorial implications separately.

The cap of 23,937,264,000 from Study 860 still exceeds 14,135,380. We have no proof that (3) must have a positive term. Unconditional positivity and host existence remain open here.
