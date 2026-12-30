# Two projections on a common edge grid

*Even parts of degrees and the cost of avoiding Petersen copies*

Zijia Zhang  ·  2026-12-30  ·  Working paper, not peer reviewed

Research, writing and formalization assisted by ChatGPT.

Assume a simple strongly regular graph with parameters (3250,57,0,1) exists. Let P count Petersen copies by vertex set. In the auxiliary graph of each oriented edge remove isolated vertices and single-edge components. Sum the positive excess of the retained order m over 144 to obtain W, as in Study 858.

## A stronger necessary condition for zero copies

```
10P + W ≥ 7,143,500.
263,640P + 99,180W ≥ 708,169,995,000.
```

Thus W at most 7,143,499 implies P at least one. We count the even parts of first-step loads and project flags of both orientations into the same grid, where a two-step identity controls their concentrations.

## Scope

We restrict the overlap of components in opposite orientations. We do not prove the required upper bound on W, unconditional positivity of P or existence of the host.

# 1  Three scales

Fix z. Each neighbour i gives the chart G(i,z) on base edge iz. Edges within the chart are undirected. Write Pz for the number of copies through z and Wz for the excess in this group.

```
Wz = Σ(i∼z) max(m(i,z)−144,0),      W = Σz Wz.
```

If Pz vanishes then Wz is at least 2,198 and at least one chart retains 273 or more vertices. If every component in the 57 charts has order at most 272, vanishing of Pz further requires Wz at least 7,119.

## Components versus the entire chart

A chart can have many small components. Bounding every retained order by 272 is stronger than bounding each component by 272. The former condition in all 57 directions gives at least ten copies through z.

Opposite charts enter the sums at different endpoints. Sections 9–10 compare them directly. The global thresholds in Sections 15–18 use the one-sided estimates alone.

# 2  Grids and first steps

First use the base edge za. The other neighbours of z and a label the rows and columns respectively. Adjacent vertices have no common neighbour and distinct nonadjacent vertices have exactly one. The common neighbour of a row and a column label gives their cell.

The absence of triangles and quadrangles gives 56² distinct cells outside the endpoint neighbourhoods. Each has 55 internal neighbours, one in each other row and column. Let H be internal adjacency. Exchange rectangle diagonals to obtain a second relation K.

```
K((i,b),(j,c)) = H((i,c),(j,b)).
```

Of the 55 targets of a cell x in K, some are adjacent to x and each other target is reached via a unique internal w. Let l(w,x) count the targets using the same first step xw.

## Direct terms

Two actual diagonals together with the endpoints and four labels give a Petersen copy. A copy through the base determines this rectangle. Each such rectangle contributes four directed direct routes, as proved in Study 857, Section 3.

# 3  Keeping even parts of degrees

Fix w and keep the K edges on its 55 internal neighbours. The degree of x is l(w,x). The sum is even, so there are at most 54 odd degrees.

```
b(d) = 2 floor(d/2) = d − (d mod 2).
Σ(x∼w) b(l(w,x)) ≥ Σ(x∼w) l(w,x) − 54.
```

The original grid has 3136×55 positions. If p(za) counts copies through the edge, the total load is 3136×55−4p(za). Write B₀ for the sum of b over the positions.

```
B₀(za) + 4p(za) ≥ 3136.                                      (1)
```

## Why change the count

Study 858 used max(d−1,0). The new count adds one at each positive even degree and agrees elsewhere. At degree two both uses count. Isolates and leaves contribute zero. The count retains the handshake restriction and survives deletion of single-edge components.

# 4  Both orientations in one grid

Rebase to iz. The neighbours x of i other than z are row labels and the neighbours a of z other than i are column labels. The matching from column a to column j sends x to Qaj(x). Use the identity on the diagonal. The same adjacency gives the row matchings.

```
(x,a) ∼ (u,j)   ⇔   a ≠ j  and  Qaj(x) = u.
```

A flag F is an ordered pair of distinct cells in the same row. Join the flags below when the displayed conditions hold.

```
F = ((x,a),(x,s)),              F′ = ((q,j),(q,d)).
x ≠ q,    a ≠ j,    Qaj²(x)=q,    Qsj(x)=q,    Qad(x)=q.       (2)
```

Taking inverses preserves the conditions on interchanging the flags. This defines G(i,z). For G(z,i) repeat in the transposed grid. Returning to the original cell names gives the same H in both charts, with the reverse flags in columns.

# 5  Accounting across base edges

Given x,a,j set u=Qaj(x) and q=Qaj(u). In the old grid at za, the start x in row i has column label (x,a). Its flipped target in row j is (q,j), since (x,a) meets (u,j) and (u,a) meets (q,j).

The route is direct for q=x. Otherwise the unique neighbour (x,s) of (q,j) in the new row x supplies the first step. The neighbour (q,d) of (x,a) in row q specifies the other flag. The degree of F is exactly the slot load. Reading the flag edge backwards changes the old base to zj.

## One table of contributions

Remove isolates and single-edge components. Keep all other vertices including leaves. Let L be the degree sum and B the sum of even parts. At fixed z group the same positions by old edge or by old row.

```
Σ(i∼z) B(i,z) = Σ(a∼z) B₀(za).
Σ(i∼z) B(i,z) + 12Pz ≥ 57 × 3136 = 178752.                    (3)
```

Each copy through z uses three incident edges. Only the sums are identified.

# 6  How much can one edge carry

Select any union of components in one orientation, totalling m flags. Project to the first and second cell of each flag. Let the multiplicities at c be f(c) and g(c).

Each edge contributes both directions. Project from the first cell of its source flag to the second cell of its target flag. Equation (2) makes this an actual H edge.

## At most one neighbour in a given row

Given a source flag and a target row, the two cells each have a unique neighbour there. Crossing determines the target flag. The reverse statement also holds. For fixed c,d the projected records therefore form a matching between the two fibres. In the transposed chart interchange rows and columns.

```
records(c,d) ≤ H(c,d) min(f(c),g(d)).
Xk = [f ≥ k],        Yk = [g ≥ k],          1 ≤ k ≤ 55.
L ≤ Σk Xkᵀ H Yk,             Σk |Xk| = Σk |Yk| = m.            (4)
```

The last step expands a minimum into products of level indicators. A cell may occur more than once.

# 7  A two-step identity

Let R and C sum along a full row or column, including the cell itself. J is all ones. Two distinct cells sharing a coordinate have a common neighbour outside. Cells differing in both coordinates are adjacent or have one common neighbour inside. Internal degree 55 supplies the diagonal.

```
H² + H + R + C = 56I + J.
M = 2H + I,       M² = 225I + 4(J−R−C),       M1 = 111·1.
```

For any real vector v let s(v) be its sum and r,c the vectors of row and column sums. Taking the quadratic form gives

```
||Mv||² = 225||v||² + 4(s(v)²−||r||²−||c||²).                 (5)
```

Set A=98M−3J. On constants it acts by 1,470. On the zero-sum space (5) bounds the norm of M by 15. Orthogonal decomposition gives norm at most 1,470 for A. Thus

```
uᵀ A v ≤ 735 (||u||² + ||v||²).                              (6)
```

Lean proves the integer version directly by sums of squares.

# 8  Degree mass in a retained graph

Let ak,bk be the two level sizes. Write T for the sum of bilinear forms over levels, D for the sum of level-size products and I₀ for the overlap of the two projections.

```
T = Σk Xkᵀ A Yk,       D = Σk ak bk,       I₀ = Σk |Xk ∩ Yk|.
```

Expand A in (4), then apply (6) at each level.

```
196L + 98I₀ − 3D ≤ T ≤ 1470m.
196B ≤ 196L ≤ 1470m + 3m².                                  (7)
```

## When projections repeat

Put p=m−a₁ and q=m−b₁. Here p denotes projection surplus, distinct from the copy count p(za) of Section 3. Above the first level the respective sizes sum to p,q.

```
D ≤ min((m−p)m, (m−q)m, (m−p)(m−q)+pq).
I₀ ≥ 2m−p−q−3136.                                           (8)
```

The first two bounds use the largest layer. The third bounds the remaining products by the product of the sums. The last bound uses inclusion and exclusion at the first level.

# 9  Coupling the two orientations

Choose unions of components in the two charts of one edge. Use primes for the second union, restoring common coordinates. Put v=m+m′. Let a be the overlap of first projections and b the overlap of second projections. At each cell take the smaller multiplicity.

```
a = Σk |Xk ∩ Xk′|,           b = Σk |Yk ∩ Yk′|.
32(T+T′) ≤ 1470 (81v − 112a + 14b).                          (9)
```

## Proof

At each level use (6) on X+X′ and Y+Y′, then on 8(X−X′) and Y−Y′. Multiply the first inequality by eight and add the second. The mixed terms cancel, leaving sixteen times the sum of the original forms.

Double both sides and sum. The first coefficient is 8+64, the second 8+1. The overlap terms give −112a and 14b. Symmetry of A gives the companion inequality exchanging a and b.

Only the shared H is required. The inequality also applies to two unions in the same orientation.

# 10  A concrete obstruction

Suppose each orientation has a component of order 280 and each degree sum is at least 3,136. By (7), both T and T′ are at least 196×3136−3×280². Substitute in (9).

```
a ≥ 270     ⇒     b ≥ 101.
```

If the first multiplicities agree at every cell, then X=X′ at every level. Apply (6) to 13X and 7(Y+Y′) and sum over levels.

```
91(T+T′) ≤ 735 (169m + 49(v+2b)).
a = 280     ⇒     b ≥ 196.                                 (10)
```

## Interpretation

The first case allows a small mismatch. The second requires identical first multiplicities. These are restrictions on overlap. The two components need not coincide and large enough overlaps remain possible.

The same bounds apply to unions of order 280. The value 3,136 is a benchmark assumption. Equation (3) gives only an aggregate demand with a copy correction.

# 11  An integer correction at level one

Take the first level X,Y of sizes a=m−p and b=m−q. Put t(c)=(HY)(c), the number of neighbours in the support of the second projection. We still write b(d) for the even part of d.

```
B ≤ Σc X(c) b(t(c)) + 2pq.                                  (11)
```

Fix a first cell c in X. The flags above c have total degree at most t(c)+q, since each target flag has at most one neighbour in the given source row. With just one source flag the degree is at most t(c).

The sum of the even parts in this group is even. With one source it is at most b(t(c)). Otherwise it is at most b(t(c))+2q. There are at most p repeated first cells. Summing proves (11).

The same statement holds from second cells to first cells, as each flag edge can be read in both directions.

# 12  Two pointwise estimates

Let x,y be the two first-level bits at one cell, t the neighbour count of Section 11 and u=2t+y. We use two integer inequalities.

```
52x b(t) + 18u ≤ u² + 400x + 80 + y.
60x b(t) + 144u + 32xy ≤ u² + 2384x + 5184 − y.               (12)
```

For x=0 complete squares about 9 and 72 and use the parity of u. For x=1 first take even t. In the order y=0,1 the right sides minus the left sides are

```
4(t−10)(t−12),              4(t−10)² + 24 − 4(t−10),
4(t−43)(t−44),              4(t−42)(t−44).
```

The second expression in the first line also equals 4(t−10.5)²+23. The others follow by evenness or by multiplying differences from consecutive integers. Odd t adds 52 or 60 respectively, covering the possible negative gap.

# 13  From cells to the grid

For the row and column sums of Y use consecutive integers 4,5 or 41,42. The sum of squares of any 56 integers of sum b has both lower bounds below.

```
Σr² ≥ 9b−1120,             Σr² ≥ 83b−96432.
```

Sum (12). Since u=MY its sum is 111b and its squared norm is given by (5). Insert (11) and put I=max(a+b−3136,0).

```
52B ≤ 400a − 1844b + 4b² + 259840 + 104pq.                   (13)
60B + 32I ≤ 2384a − 16424b + 4b² + 17028480 + 120pq.         (14)
```

Both bounds also hold with a,b interchanged. The first is suited to about five projected points per row and the second to about forty-two.

## Integer checks

Near the endpoints, first bound p,q with (7) and (8), then use the two versions of (13) or (14). Only integers are needed.

# 14  The first critical interval

We claim that m at most 272 implies B at most 3,134. Suppose B is at least 3,136. Equation (7) requires m at least 270. If p is at least nine then D is at most 263×272, contradicting (7). Likewise for q.

Put r=p+q. For 9≤r≤16 we have D≤272²−270r+r²/2. This decreases on the interval and even r=9 falls short. Thus r≤8. Average the two versions of (13).

```
52B ≤ 4m²−1444m+259840
      + (722−4m)r + 2(p²+q²) + 104pq.
```

The last three terms total at most −358r+27r²≤0, since 2(p²+q²)+104pq=2r²+100pq. The rest is largest at 272 and equals 163,008, below 52×3136. As B is even,

```
m ≤ 272     ⇒     B ≤ 3134.                                 (15)
```

By (3), if all 57 charts obey this size limit then 12Pz≥114, giving Pz≥10.

# 15  The second critical interval

To allow different sizes in the charts we need one linear estimate. Put s=max(m−144,0). For m≤2341 we prove

```
2197(B−1396) ≤ 99178s.                                     (16)
```

Up to 144 use (7) and evenness to get B≤1396. From 145 to 2300 the quadratic upper bound in (7) minus the target line is convex, so the endpoints suffice.

For m≥2300, (8) gives D≤m²−m(p+q)/2. Including the first-level overlap strengthens (7) to

```
196B ≤ 1274m + 3m² + 307328 − (3m/2−98)(p+q).               (17)
```

From 2300 to 2338 again check the endpoints. At 2338 dropping the last term gives B≤100432, whereas (16) permits 100438.

The last three values require a separate estimate. Equation (17) alone falls short.

# 16  The last three integers

Suppose 2339≤m≤2341 and (16) fails. Equation (17) forces p+q≤8. For a sum of at least nine, (17) at these three orders gives bounds below 100355, 100433 and 100511 respectively, each insufficient to violate (16).

Expand (14) at a=m−p and b=m−q. After moving 32I to the right, the change relative to p=q=0 is

```
−2352p + (16456−8m)q + 4q² + 120pq ≤ 0.
```

Use p=q=0 and round down to an even value. The right column gives the largest even integer permitted by (16).

```
m                  B from (14)                  line (16)
2339                   100386                      100482
2340                   100464                      100528
2341                   100540                      100574
```

All three contradict the assumption of failure. The line follows. These are arithmetic ceilings, with no assertion of attainability.

# 17  Local excess at least 2,198

If Wz≤2197 then every chart has m≤2341. Apply (16) term by term and use (3). The constant 99180 equals 57×(3136−1396).

```
2197 × 99180 ≤ 12 × 2197 Pz + 99178 Wz.                       (18)
```

If Pz=0 even Wz=2197 falls short. More generally put h=2198−Wz≥1. Equation (18) requires 12×2197 Pz at least 99178(h−1)+4394, so Pz>h−1.

## Removing the size hypothesis

For Wz≥2198 both inequalities below follow from the excess term alone. Thus they hold at every vertex. The second relaxes 99178 to 99180.

```
2198 ≤ Pz + Wz.
2197 × 99180 ≤ 26364 Pz + 99180 Wz.                         (19)
```

A single vertex with Wz≤2197 certifies a copy through that vertex. If Wz=0 at a vertex then at least 8,265 copies contain it.

# 18  Global bounds and component sizes

Count each copy by vertex set. Since Σz Pz=10P, summing over 3,250 vertices gives

```
10P + W ≥ 7,143,500.
263640P + 99180W ≥ 708169995000.                             (20)
W ≤ 7,143,499       ⇒     P ≥ 1.
W ≤ 55,249          ⇒     P ≥ 2,665,341.
W = 0               ⇒     P ≥ 2,686,125.
```

The last two lines assume much stronger concentration. This approach no longer needs W as small as 55,249 to imply positivity.

## If all components are small

When each component size c is at most 272, (7) applied separately gives 196B≤(1470+3×272)m=2286m. If Pz=0 then

```
196 × 178752 ≤ 2286 (8208 + Wz),        Wz ≥ 7119.
```

Hence P=0 with no component larger than 272 anywhere requires W≥23,136,750. A smaller W and P=0 force a large component somewhere.

# 19  Can both charts have large components

First keep the grid matching laws and the absence of triangles. In the following example the two charts share a single 56×56 grid. Both contain connected 4-regular components of order 3,136.

Work modulo 56 and set h(0)=0, h(28)=28 and h(−j)=−h(j). The successive values from h(1) to h(27) are

```
36, 8, 13, 50, 12, 52, 39, 9, 15, 23, 25, 1, 34, 26,
53, 21, 27, 18, 32, 2, 7, 37, 10, 16, 42, 11, 51.
Qaj(x) = x+h(j−a).
```

The function is odd in the sense h(−j)=−h(j), independently of permutation sign. It is bijective and supplies both sets of matchings. Transposition replaces h by its inverse.

A triangle requires nonzero r,s,r+s with h(r)+h(s)=h(r+s). Lean checks every case and rules them out. There are quadrangles, as detailed in Section 21.

# 20  Explicit connectivity certificates

Write (x,a,r) for the flag ((x,a),(x,a+r)). Let f be h or its inverse. Use j for the column difference and t=2f(j). By (2), for nonzero t with r=j−f⁻¹(t) there is an edge

```
(x,a,r)  —  (x+t,a+j,−r).
```

Use r=8 in the forward chart and r=23 in reverse. All increments (t,j) are listed below. The opposite layer uses their negatives.

```
r = 8      (48,6)     (12,13)     (52,14)     (54,44)
r = 23     (40,2)     (26,34)     (10,46)     (14,49)
```

Subtract the first entry in a line from each remaining entry. This gives three two-step translations. The two columns below give integer combinations yielding (2,0) and (0,1) in order.

```
                      (2,0)                       (0,1)
r = 8              (6,−3,1)                    (−5,0,−2)
r = 23             (−3,−8,0)                   (−5,0,7)
```

Each sign layer reaches all 28×56 positions of the same row parity. One step changes sign and preserves parity. Each component therefore has exactly 3,136 vertices.

# 21  Which condition is missing

Adjacency in this example is given by translation. For increments u=(36,1) and v=(8,2) the cells 0,u,u+v,v are distinct and cyclically adjacent. Opposite cells have two common neighbours, violating the counting used in (5).

## Direct reconstruction of the flag graphs

The program evaluates (2) for all column pairs and starting rows, then searches the full adjacency lists. The table uses no translation quotient. The last column counts 4-regular components of order 3,136.

```
f                 m                  B              count
h              43904             100352                2
h⁻¹            47040             106624                2
```

These values show that the matching laws and triangle exclusion alone permit coexistence. They give no degree-57 Moore graph data and imply no equality case for (20).

# 22  Verification and scope

Lean 4.19.0 checks 68 theorems, including the integer version of (6), the bilateral estimates, first-level corrections, both critical intervals, neighbourhood parity, vertex aggregation and (20). It also checks inversion, absence of triangles, the increment lists and generating identities of the example.

## Inputs for review

The paper supplies the host-to-grid construction, slot-to-flag correspondence, assembly of projection counts, grid moment identity and copy incidences. Lean starts at the stated interfaces. Connectivity in the example follows from the translations and is checked separately by full traversal.

The program also examines all 350 oriented grids of the Hoffman–Singleton graph. Its actual G is empty, so subgraphs of the larger crossed graph exercise the projections. At the critical orders the program independently minimizes the sum of squares of the row sizes.

# 23  The remaining obstruction

At a vertex in no Petersen copy, the 57 charts must simultaneously satisfy

```
ΣB ≥ 178752,       max m ≥ 273,       Wz ≥ 2198.
```

If Wz there is below 7,119, some direction must have a connected component of order at least 273. That component must also obey the overlap inequalities with the opposite chart.

## What to control next

Equation (9) restricts the overlap discrepancy, but does not force the projections close together or far apart. Their actual placements must also satisfy the square relation (2). A forced discrepancy for high-load components could narrow the allowed range further.

Each chart begins with 172,480 possible flags. There is no proof here that the actual W is at most 7,143,499. The advance is a stronger necessary spread for zero copies together with testable restrictions on opposite charts.

For background see Study 857, Sections 1–6 and Study 858, Sections 3–11.
