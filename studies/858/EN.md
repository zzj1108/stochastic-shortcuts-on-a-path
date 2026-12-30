# Permutation squares under a change of base edge

*Route repetition and conditional bounds for Petersen copies*

Zijia Zhang  ·  2026-12-30  ·  Working paper, not peer reviewed

Research, writing and formalization assisted by ChatGPT.

Assume a simple strongly regular graph with parameters (3250,57,0,1) exists. Let P count Petersen copies by vertex set. Study 857 bounded the repetition of two-step routes from below in each edge grid. Regrouping the grids around a vertex now gives upper bounds.

## Two global inequalities

Each ordered choice (i,z) gives a graph determined by squares of column matchings. Delete isolated vertices and components consisting of a single edge. Let m count the remaining vertices. Sum the excess of m over 144 across all directions to obtain W.

```
2340 P + 63 W ≥ 3,334,500,          130 P + W ≥ 55,250.
```

If W vanishes then P is at least 1,425. If P vanishes then the 57 directions at each vertex together exceed the threshold by at least 17. This is a local test. The bound 1,425 is conditional.

The unconditional upper bound of 166,208 repetitions per original edge remains well above the copy-free lower bound of 1,568.

# 1  Starting from the previous lower bound

Take a base edge za. The other neighbours of z label rows and those of a label columns. Adjacent vertices have no common neighbour and distinct nonadjacent vertices have exactly one. Thus triangles and quadrangles are absent. Each cell is the unique common neighbour of its row and column labels.

Flip every internal edge to the opposite diagonal of its rectangle. Each start has 55 targets, one in every other row and column. An adjacent target gives a direct route. Otherwise the unique two-step route has its intermediate vertex inside the grid.

## Counting convention

A first step used l times from the same start contributes max(l−1,0) repetitions. Summing over all directed starts gives E(za). Direct routes occupy no first-step slots. Write p(za) for the number of copies through this edge. Section 6 of Study 857 gives

```
E(za) + 2p(za) ≥ 1568.                                       (1)
```

Swapping z and a transposes the grid, so E(za)=E(az). We take (1) as input. The upper bounds below do not assume P vanishes.

# 2  An absolute bound at a start

Fix a start. Let d count direct routes, k the used first steps and e the repetitions. If there is just one used first step, write w for its endpoint. Targets reached via w cannot be in its row or column.

```
d + k + e = 55.
```

When d=0, w cannot be a target. The targets in its row and column are therefore different, and at least one more first step is needed. When d≥1, a two-step route implies k≥1. If there are none then e=0.

```
e ≤ 53,               E(za) ≤ 3136 × 53 = 166,208.
```

Summing over the 92,625 unoriented edges gives 15,395,016,000. This bound uses the fact that the targets at each start cover the other rows and columns. The actual permutations after changing base edge give additional deductions below.

## Why change the base edge

A separate allocation at each start misses a constraint. In an actual graph two different readings must use the same matchings. We pair those readings as the ends of a single undirected edge.

# 3  Coordinates at iz

Fix z and choose one of its 57 neighbours i. In the grid based at iz the row labels x belong to N(i) without z, and column labels a to N(z) without i. From now on (x,a) is a cell in this new grid. The matching from column a to column j takes row x to Qaj(x).

```
(x,a) ∼ (u,j)   ⇔   u = Qaj(x)      (a ≠ j).
Qja = Qaj⁻¹,              Qaa = id.
```

Each cell has two neighbours outside and 55 inside the grid. The absence of short cycles gives one neighbour in every other row and column. Thus Qaj for distinct columns has no fixed point. For fixed x,a the values Qaj(x) run through the rows as j varies, including the identity convention.

## Two roles for a label

When a is used as the endpoint of the old base edge za, the starts in its row i are precisely the 56 new row labels x. The old column label is b=(x,a), since x is adjacent to both i and b.

# 4  The square determines the target

Fix x,a and choose j distinct from a. Apply the same row permutation twice.

```
u = Qaj(x),       q = Qaj(u),       b = (x,a).
v = (u,j),        c = (u,a),       y = (q,j).
```

In the old grid za, x occupies (i,b) and y occupies (j,c). The other corners are u and v. Indeed b is adjacent to v, c is adjacent to y, and u is adjacent to v. Thus y is the flipped target of x in the old row j.

We have q=x exactly when x is adjacent to y. Otherwise take the unique neighbour w=(x,s) of y in new row x. It is also adjacent to the old start x and gives the unique first step.

```
Qsj(x)=q,             s ≠ j,             s ≠ a.
```

The last inequality follows from q differing from u. Each solid segment in the diagram is an edge. The two applications of Qaj use different cells.

# 5  Reversing the reading

When q differs from x let (q,d) be the neighbour of b in new row q. Then Qad(x)=q. Call an ordered pair of distinct cells in the same row a flag, denoted below by a row and two column labels.

```
F = (x ∣ a,s),               F′ = (q ∣ j,d).
Qaj²(x)=q,          Qsj(x)=q,          Qad(x)=q.                 (2)
```

Taking inverses gives Qja²(q)=x. After interchanging the two flags the last two relations in (2) exchange roles and reverse direction. A route at za is thus paired with exactly one route at the different base edge zj.

## The auxiliary graph G(i,z)

Join the two flags. A directed reading is determined by x,a,j and its reverse by q,j,a. The ordered pair of flags recovers those three inputs, so there are neither multiple edges nor loops.

The degree of F counts exactly the routes from x via w=(x,s). The contribution to repetitions is its degree above one.

# 6  Regrouping and square multiplicity

Let Ê(i,z) sum the excess of degrees over one in G(i,z). For fixed z the old starts at za split uniquely according to their row label i. Consequently

```
Σ(i∼z) Ê(i,z) = Σ(a∼z) E(za).                                 (3)
```

There is no assertion of termwise equality. Sum (1) over the edges incident with z. Each of the Pz copies through z uses three edges there.

```
57 × 1568 ≤ Σ(i∼z) Ê(i,z) + 6Pz.                              (4)
```

## A further deduction at each start

For fixed x,a let ρ be the largest multiplicity of a value q different from x among Qaj²(x) for j distinct from a. Use zero if none occur. Given s and q, the equation Qsj(x)=q fixes j. Thus repeated occurrences of a single q require distinct first steps.

```
k ≥ ρ,         e + max(ρ+d−2,0) ≤ 53.                          (5)
```

Here d again denotes the direct count. Formula (5) follows from Section 2 and k+e+d=55. It gives a data-dependent upper bound even without building the auxiliary graph.

# 7  Geometry of the crossed edges

Drop the square condition in (2) and retain the last two relations. Call the larger graph D(i,z). For every edge of D the first cell of one flag is adjacent to the second cell of the other, and the remaining two cells are adjacent. Both are genuine edges of the iz grid.

Adjacent flags lie in different rows. Given a flag and another row, each cell has a unique neighbour there. Thus at most one neighbouring flag lies in that row. Two distinct flags in one row cannot share a neighbour.

## Two distinct flags have at most one common neighbour

Choose a position in which the two flags differ. The opposite position in any common neighbour must be a common neighbour of those distinct cells and is therefore unique. That position fixes the row of the whole flag and hence the remaining position.

There are no quadrangles in D or its subgraph G. This step uses the matching and short-path properties without any permutation sign hypothesis.

# 8  Triangles certify copies

A triangle of D uses three distinct rows with two cells in each. The crossed edges between every pair of rows form a hexagon on the six cells. The cells in a given row are opposite on the hexagon. Add the three row labels and their common neighbour i to obtain a Petersen copy avoiding z.

Number the rows 0,1,2. Label i by {3,4}, row r by {0,1,2} minus r, and its two cells by {r,3} and {r,4}. Adjacency is exactly disjointness.

Conversely a copy through i avoiding z gives three rows. All six outer vertices are in the iz grid since another contact with z would violate uniqueness of common neighbours. Ordering the cells in the first row forces the orders in the other two. The closing edge is consistent on the hexagon. There are exactly two triangles.

Let τ(i,z) count triangles in the smaller graph G. The square condition may discard triangles, so the exact multiplicity two in D gives only an upper bound in G.

# 9  Internal and external incidences

The Petersen graph has diameter two. Vertices already joined by a two-step path inside a copy cannot have another such path in the host. Adjacent vertices cannot have a common neighbour either. Thus a vertex outside a copy has at most one neighbour in it.

Let Oz count copies avoiding z with a vertex adjacent to z. By Section 8 each such copy can contribute triangles for only one i.

```
Σ(i∼z) τ(i,z) ≤ 2Oz,               Pz + Oz ≤ P.                 (6)
```

## Counting in the opposite order

Fix a copy. Each of its ten vertices has 57−3 outside neighbours and all these outside neighbours are distinct. It contributes ten times to Pz and 540 times to Oz.

```
Σz Pz = 10P,                      Σz Oz = 540P.
```

The factor 10 belongs to the original edge counts in (4). The factor 540 belongs to triangles of the auxiliary graphs. The two coefficients play different roles.

# 10  Which vertices to retain

Each G has 172,480 candidate flags. Remove isolated vertices and entire components consisting of two vertices and one edge. Keep everything in the other components, including leaves next to higher-degree vertices. There is no iterative removal of leaves.

The removed vertices contribute no repetitions. Retained vertices keep their degrees and all triangles survive. Write m for the retained order, dᵥ for the degree at v, L for the degree sum and e for the repetition count. From this point e denotes the whole reindexed count Ê.

```
L = Σv dᵥ = m + e,                L ≡ 0   (mod 2).
```

## The row restriction

Let r₁,…,r₅₆ be the retained row sizes, including zeros. Write R for the number of ordered same-row pairs including the diagonal. Let r(v) be the size of the row containing v.

```
R = Σrᵢ² = Σv r(v),                 R ≥ 5m − 336.
```

The last step uses (rᵢ−2)(rᵢ−3)≥0 on every row.

# 11  A two-step bound at every vertex

Fix v and list its one-step walks and two-step walks without immediate return. Their number is the sum of neighbour degrees. By Section 7 every endpoint is in a different row from v. Two distinct two-step walks cannot end at the same vertex. Overlaps with one-step walks come in pairs from triangles through v.

Write tᵥ for the number of triangles through v. Counting locally and then summing gives

```
Σ(u∼v) dᵤ + r(v) ≤ m + 2tᵥ.                                  (7)
Σv dᵥ² + R ≤ m² + 6τ.                                       (8)
```

Use d²≥23d−132, the secant at consecutive integers 11 and 12. Substituting L=m+e and the row bound from Section 10 gives an upper bound for arbitrary m.

```
23e ≤ m² + 104m + 336 + 6τ.                                  (9)
```

For larger m one may replace 11 by any nonnegative integer k and use d²≥(2k+1)d−k(k+1). The choice 11 is suited to the critical range.

# 12  The boundary at 144

At m=144 and τ=0, (9) gives only 23e≤36,048. The parity of m+e implies e≤1,566. We now use (7) at individual vertices to lower this value by four more.

In this section and Section 13 take m=144. Call vertices of degree at least 12 high and let H be their number. Let Y measure the total above 12 and Z the total below 12. D is the signed difference.

```
Y = Σv max(dᵥ−12,0),          Z = Σv max(12−dᵥ,0).
D = Z−Y = 12m − L = 1584−e,              H ≥ 144−Z.
```

Use integrality again. For d≥12 the slack d²+132−23d=(d−11)(d−12) is at least 2(d−12). At lower degrees nonnegativity suffices. Substitute in (8), using m=144, to obtain

```
R + 2Y ≤ 23D + 6τ.                                           (10)
```

# 13  High vertices need low neighbours

For each high v count 12 for each neighbour in (7), then deduct its shortfall below 12. This gives a lower bound on the left side. Since m=144 the constant term cancels.

```
12(dᵥ−12) + r(v) ≤ Σ(u∼v) max(12−dᵤ,0) + 2tᵥ.
```

The shortfall at a low vertex can be used by at most 11 neighbours. Let hᵢ count high vertices in each row and put R₊=Σhᵢrᵢ. Sum over high vertices.

```
12Y + R₊ ≤ 11Z + 6τ,               Y + R₊ ≤ 11D + 6τ.          (11)
```

In each row r²+hr≥7r+3h−12. For r≥3 use (r−3)(r−4)≥0 and h(r−3)≥0. For r≤2 the worst choice is h=r.

```
R + R₊ + 3Y ≥ 7×144 + 3H − 672 + 3Y ≥ 768 − 3D.
37D + 12τ ≥ 768.                                            (12)
```

The last step adds (10) and (11). With no triangles D is at least 21 and must be even, hence is at least 22. This yields e≤1,562.

# 14  Assembling the interval

Put s=max(m−144,0). For m≤160 we claim

```
3e ≤ 4686 + 63s + 2τ.                                       (13)
```

For m≤143, (9) gives 23e≤35,657+6τ, which suffices. When m=144 put δ=e−1,562. Only positive δ needs attention and it is even. By (12),

```
37δ ≤ 46 + 12τ.
```

For δ=2 at least three triangles are needed. For δ≥4 the inequality forces 12τ≥18δ. Both give 3δ≤2τ.

For m=145 set δ=e−1,583, again even. By (9), 23δ≤32+6τ. When δ=2 at least three triangles are needed. For δ≥4 we have 6τ≥9δ.

Finally for 146≤m≤160 we have s≥2. Expand (9) directly.

```
23(e−1562) ≤ (m+248)s + 122 + 6τ ≤ 469s + 6τ.
```

Since 469 is less than 23×21 this implies (13).

# 15  Combining the directions at one vertex

Fix z and build G(i,z) for its 57 choices of i. Write Wz for the sum of their s values. Pz counts copies through z and Oz counts copies touching z from outside.

```
Wz = Σ(i∼z) max(m(i,z)−144,0).
```

If Wz≤16 then every m is at most 160 and (13) applies. Multiply (4) by three, substitute the upper bounds direction by direction and apply (6).

```
3 × 57 × 1568 ≤ 18Pz + 57 × 4686 + 63Wz + 4Oz.
1026 ≤ 18Pz + 4Oz + 63Wz.                                   (14)
```

If Wz≥17, the term 63Wz alone exceeds 1,026. Thus (14) holds for every z with no prior assumption about the sizes of the auxiliary graphs.

## Two immediate consequences

If P=0 then every Wz is at least 17, so every z has some i with m(i,z)≥145. A single z with Wz=0 gives P≥57 since Pz+Oz≤P.

# 16  Global bounds and integer rounding

Let W sum Wz over all 3,250 vertices. Sum (14) using the internal and external coefficients of Section 9.

```
3,334,500 ≤ 2340P + 63W,             2340 = 18×10 + 4×540.
```

We can round separately at each z. When Wz≤16, changing 63 to 18 on the right side of (14) costs at most 45×16. When Wz≥17 the term 18Wz suffices.

```
306 ≤ 18Pz + 4Oz + 18Wz,            55,250 ≤ 130P + W.
```

## Using both bounds

When W=0 the first bound gives P≥1,425. When W≤55,249 the second gives P≥1. Both depend on the actual W. Setting it to zero requires justification.

```
W                       0         30,000        52,000        55,249
P ≥                 1,425              618               25                  1
```

Each column takes the stronger of the two bounds rounded upward. A triangle in any one direction also certifies a copy directly by Section 8.

# 17  Independent checks of rebasing

The program first enumerates x by column pair a,j and builds adjacency lists by squaring. Independently it fixes a,s and x and scans target columns j. After computing q from Qsj it tries every intermediate row u, requiring the reverse steps from q to u and u to x. The complete adjacency sets must coincide.

For the Petersen and Hoffman–Singleton graphs the program reconstructs every oriented grid, extracts copies directly from induced ten-vertex graphs and independently recovers copies from every triangle of D in Section 7.

```
degree        oriented grids        copies        D triangles        returns
3                         30                     1                     0                 120
7                       350                 525            42,000            63,000
```

In degree seven each external incidence was also checked to give exactly two triangles. The total is 525×10×4×2. In both examples all the matchings consist entirely of transpositions. Thus D may have triangles even though G is empty.

# 18  Nonzero repetitions and verification

To exercise the nonzero branch, take h modulo eleven swapping 1 with 2 and −1 with −2 while fixing the other values. Form the following artificial matchings.

```
Qaj(x) = x + h(j−a)    (mod 11).
```

They satisfy inversion and the Latin property but have triangles, so do not form a Moore grid. Both algorithms give 484 vertices of degree zero, 242 of degree one and 484 of degree two. Deletion of isolated vertices and single-edge components leaves 484 vertices and excess 484.

## Lean 4.19.0

The 85 theorems of P858.lean cover rebasing equations, crossed edges, the induced copy and both orders of a triangle, second moments, the boundary at 144, aggregation and rounding. The independent program checks (13) by minimizing the required triangle count for every m,e in range.

Construction from the host, graph-to-count identifications, row grouping, the converse from copies to triangles, incidence counts and (1) from Study 857 are inputs to this formalization. The verification notes detail the interfaces.

# 19  What remains

We obtain a test using the actual column matchings. For a chosen z and each i, enumerate x,a,j, skip square returns and join flags by (2). To compute m one needs only each degree and the degrees of its neighbours.

```
m = Σv [dᵥ ≥ 2 or (dᵥ = 1 and its neighbour has degree ≥ 2)].
```

A single Wz≤16 forces a copy somewhere in the graph. A large Wz does not imply absence of copies. Under P=0 the total excess over 57 directions must be at least 17. Each direction has 172,480 candidate flags, leaving considerable room in this test alone.

## Next question

The two directions of a base edge give auxiliary graphs from the row and column matchings respectively. They enter the present global sums separately. Restricting large components occurring simultaneously in the two directions may narrow the possible range of W.

This work does not establish the required cap on W, unconditional positivity of P or existence in degree 57. Related results are in Studies 402 and 857.
