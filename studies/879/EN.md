# Support edges and hexagon counts in flip components

*Study 879   ·   From matchings to global bounds*

Zijia Zhang  ·  2027-01-01  ·  Working paper, not peer reviewed

Research, writing and formalization assisted by ChatGPT.

Assume a Moore graph of degree 57 and diameter two. Let c count hexagon flip components, P count Petersen copies and I count incidences of components with their support edges.

## Main results

Each open component uses at least 117 edges and contains at least 810 hexagons. The earlier floors were 114 and 760. Every two host edges share a component.

```
810c ≤ 2,662,660,000 + 800P
92,741 I ≥ 92,625 (92,624 + 117c − 102P)
```

Two fifteens on a pentagon sharing a receiver at their long ends require weight at least 40 there. We also quantify how large a component must be when I is near its minimum.

These bounds do not yet force positive P. Section 32 states the scope of formal verification.

# 02   Graph and components

The host G has 3,250 vertices and no triangles or quadrangles. Two distinct nonadjacent vertices have a unique common neighbour. Write B for the number of edges and T for the number of unoriented hexagons.

```
B = 92,625       T = 2,662,660,000
```

Adjoin to each hexagon the common neighbour of each opposite pair of vertices, obtaining a nine-point state. A flip replaces one added point by the common neighbour of the other two.

Study 872 shows that each Petersen copy gives one closed component of ten states. The remaining components are open. Copies are counted by vertex set.

The support of a component is the union of the vertices and edges in its states. Write s, E and N for its vertex count, edge count and state count. Closed components give 10, 15 and 10. Open components have minimum support degree at least four and N divisible by ten.

# 03   Far pairs and component colours

Two edges are far when their four endpoints induce just those edges. Pair their ends across and insert the unique two-step paths. The two choices give precisely two hexagons related by a flip. Each hexagon has three opposite pairs.

A far pair therefore has a unique colour, its component. Each edge has 86,240 far partners. As in Study 872, Section 4, deleting the closed neighbourhoods of both ends leaves 56² vertices of internal degree 55.

```
56² × 55 / 2 = 86,240        3T = 86,240 B
```

In component K let w(e) count the far partners of e of that colour. By Study 873, Section 4, w is positive exactly on the support. Let W denote the sum of weights.

```
W = 3N          I = Σ E
```

# 04   Every two edges share a component

Far pairs are covered. Two disjoint edges with a cross adjacency lie at the ends of a three-edge path. Its endpoints cannot be adjacent. Their unique common neighbour is off the path, completing a pentagon. For incident edges first extend to a three-edge path.

Every pentagon occurs in a state. By Study 873, Section 5, match its outside neighbours in star order and take four consecutive ones together with the pentagon. This proves common coverage, possibly with multiplicity for near pairs.

Let S be the largest support size in edges. Fix e. Its incident components must cover the other B−1 edges. Round up separately at each edge.

```
Σ_{K containing e} (E_K − 1) ≥ B − 1
I ≥ B ceil((B − 1)/(S − 1))
```

# 05   An edge of least multiplicity

Take an edge e of minimum multiplicity r. Its r components contribute at least B−1+r incidences jointly. Each remaining component contributes at least 117, reduced to 15 for a closed component. Sections 13–16 prove the floor of 117.

```
I ≥ B − 1 + r + 117(c − r) − 102P
Br ≤ I
(B + 116) I ≥ B (B − 1 + 117c − 102P)
```

If no support is full, r is at least two. Conversely, when I is less than 185,250 some edge belongs to just one component. That component covers all B edges, and a second full support is impossible.

Other components can remain. We next bound the number of states they can retain.

# 06   Capacity of a family

In Sections 6–10 choose any family of components. E now counts distinct edges in their support union. N is the sum of their orders. Let F count ordered far pairs internal to the union. Since each unordered far pair has one colour, 3N≤F.

Let A be the adjacency matrix of G, M its unsigned vertex by edge incidence matrix and D the far relation on edges. Use J for the all-ones matrix of the appropriate size and Id for the identity.

```
A² = 56 Id − A + J       MMᵀ = 57 Id + A
D = J − Id + Mᵀ(Id − A)M
```

For the last formula count endpoints. On the diagonal two equalities cancel two adjacencies. Incident edges have one equality and two adjacencies. Disjoint edges have at most one cross adjacency by girth.

# 07   A sum of squares with integer coefficients

Let u be B times the union indicator minus the constant vector E. Put r=Mu, p=(7 Id−A)r, q=(8 Id+A)r and z=Mᵀp. Write U and R for the squared norms of u and r, and H for the inner product of r with Ar.

The coordinates of r sum to zero. Section 6 gives Ap=−8p. Thus the squared norm of p is fifteen times its inner product with r and MMᵀp=49p. Expansion gives

```
uᵀz = 7R − H      zᵀz = 735 uᵀz
qᵀq = 120R + 15H
3675(441U − R + H)
    = 3 ‖735u − z‖² + 98 ‖q‖² ≥ 0
```

Consequently uᵀDu=−U+R−H≤440U. This calculation uses only two-step counts in the host.

# 08   A lower bound from the order distribution

Every row of D sums to 86,240. Translate the quadratic form of Section 7 back to the union counts.

```
U = B² E − B E²
uᵀDu = B² F − 86,240 B E²
3N ≤ F ≤ 440 E + 85,800 E² / B
```

Write x=E/B and y=N/T. We get 196y≤x+195x². Solve separately for each component and round up before summing.

```
f(n) = B (√(1 + 152,880 n/T) − 1) / 390
I ≥ 15P + Σ_{open K} max(117, ceil(f(N_K)))
```

One may also group components, since each union size is at most the sum of the individual sizes. If each order is at most one million, monotonic decrease of f(n)/n alone yields I at least 4,200,946.

# 09   Omitted edges inside the vertex set

Suppose m host edges have both endpoints in the union vertex set but are omitted from its edges. Let k≥3 be a lower bound on the minimum degree of the union. Orient each omitted edge xz both ways. Take a support neighbour y of x.

Now y and z are nonadjacent with unique common neighbour x. Take support edges yy′ and zz′ with y′ different from x. Automatically z′ differs from x. Neither y′z nor z′y is an edge. For each y′ at most one z′ is adjacent to it by girth.

At least k(k−1)² choices per orientation give far pairs of colours outside the family. Otherwise one of the two pairings uses yxz and forces xz into the union.

Each unordered far pair occurs at most four times. There are four endpoint pairs across the edges. The two-step path is unique and so is its orientation when exactly one segment is missing.

# 10   Cost of an omitted edge

Section 9 gives at least 2mk(k−1)²/4 unused unordered far pairs. Returning to ordered counts gives a stronger inequality for any family.

```
3N + k(k−1)² m ≤ F ≤ 440 E + 85,800 E² / B
k = 3     3N + 12m ≤ F
k = 4     3N + 36m ≤ F
```

For open components alone the second coefficient always applies. At fixed E each omitted internal edge lowers the state upper bound by twelve. The edge must be absent from the whole union.

If the selected colours exhaust the internal far pairs, the union is induced. Also any two distinct nonadjacent vertices of the union have their common neighbour inside it. Otherwise choose support edges at these two vertices as in Section 9 to obtain an unused far pair.

# 11   Concentration at low incidence

For I below 2B take the unique full-support component K from Section 5. The remaining support union has at most Δ=I−B edges. Apply Section 8 to that entire family. Write M for the largest component order.

```
3(T − M) ≤ 3(T − N_K) ≤ 440 Δ + 85,800 Δ²/B
I ≥ B + ceil(f(T − M))
```

The second line holds unconditionally because f is at most B when I≥2B. The first line does not assume that K itself is largest.

At any fixed edge all far partners assigned to other colours belong to the remaining support union. The weight in K at every edge is therefore at least 86,240−Δ.

# 12   Numerical implications

Suppose I is at most the first entry on a row. Orders are rounded to multiples of ten. The final entry bounds the weight at every edge of the same full-support component.

```
I cap          N_K floor        w_K floor
 93,000     2,662,561,580           85,865
 95,000     2,660,570,000           83,865
100,000     2,644,784,040           78,865
110,000     2,566,896,320           68,865
120,000     2,427,254,220           58,865
150,000     1,637,801,580           28,865
```

For example at one hundred thousand, Δ is at most 7,375. The remaining components have at most 17,875,964 states, rounded down to 17,875,960.

These are conditional implications. If all states belong to one component then I=B and the capacity inequality is sharp.

# 13   Degrees of an open support

Return to a single open component and use support degrees. A degree-four point or a twelve gives E≥154 by Study 874, Sections 18–19. The label scoring of Study 878, Sections 25–28, can be summed just for this component. An incidence earns at least 2,400 and each label of its colour earns at most 360 over its pentagon.

```
2400 E ≤ 360 × 6N / 5 = 432N      N ≥ 860
```

Henceforth the minimum degree is at least five and there are no twelves. Let a count points of degree five and b those of degree at least seven. By Study 874, Sections 13 and 21, all neighbours of a five have degree at least seven, and

```
35s ≤ 12E        6s + b ≤ 2E + a
```

Each five consumes twenty ordered pairs of high-degree neighbours. Two fives cannot share a pair by girth.

```
20a ≤ b(b−1)
```

# 14   Supports below 39 vertices

The sum of neighbour degrees at any vertex is at most s−1 by expansion through two layers without repeats. If s≤38 the maximum degree is at most seven and every seven has at least five neighbours of degree five.

If there is a five, two layers from it reveal at least 1+5×4 fives. Starting at a neighbouring seven gives at least as many sevens. This requires at least 42 vertices.

Thus the minimum degree is at least six. The bound on neighbour degrees now forces maximum degree at most six. In the six-regular case a two-layer ball has 37 points. Only 37 and 38 remain.

For s=37 the support adjacency matrix X satisfies the following equation. On the orthogonal complement of constants the conjugate roots have equal multiplicities. The resulting trace is 6−18, impossible.

```
X² + X = 5 Id + J
```

# 15   Excluding order 38

At s=38 each vertex misses just one vertex within distance two. This is a symmetric fixed-point-free pairing with permutation matrix L. Hence

```
X² + X = 5 Id + J − L
```

Regularity implies that X commutes with L. On the positive eigenspace of L, coordinates are equal on pairs and the dimension is nineteen. The rational invariant space left after removing constants has dimension eighteen and satisfies X²+X=4 Id.

The roots (−1±√17)/2 each occur nine times. The trace of X on the whole positive space is 6−9=−3. Yet the projection is (Id+L)/2. Both X and XL have zero diagonal since paired points are nonadjacent. This gives trace zero, a contradiction.

```
s ≥ 39
```

# 16   The extra cost of degree five

If a>0 and E≤3s then b≤a. By Section 13 we have 20a≤b(b−1), so b≥21 and hence s≥42.

When a=0 the degree sum gives E≥3s. Using 35s≤12E for s≥42 gives a common floor for every open component.

```
E ≥ 117        I ≥ 117c − 102P
```

If a>0 and s=39 the maximum degree is still at most seven. Each seven has at least four neighbours of degree five, so 4b≤5a. If a≤14 then b≤17. For b≤16 we have b(b−1)≤15b≤75a/4, short of 20a. For b=17 we get a=14 yet 272 is less than 280.

```
s = 39, a > 0       ⇒       a ≥ 15, E ≥ 118
```

# 17   Twenties in a six-regular support

If a=0 and s≤40, neighbour degree sums force a six-regular support. At a base xy use the other neighbours of x and y as rows and columns. A cell is the unique common neighbour of its row and column. The edges between cells are exactly the far partners of xy.

At most five positions per side are active. By Study 873, Section 7 and Study 875, Sections 15–17, neither eighteen nor twenty-one is possible. Without fifteens the minimum weight is twenty. There are two shapes at twenty.

```
4 × 5     cyclic links on both sides
4 × 4     complete links on both sides
```

Two rows are linked if an edge of the colour connects them, and likewise for columns. A row link gives disjoint column permutation cycles of length at least three. Every active row has at least two partners.

# 18   Four successive meetings

In the cyclic case use four rows and five columns with indices modulo four and five. Each forward grid step adds one to both coordinates. For consecutive permutation steps on a row pair, the two flips of Study 873, Section 6 force the meeting t of p and q below onto a further support row, distinct from i and i+1 and from the opposite base endpoint.

```
p=(i,j)             q=(i+1,j+2)
u=(i−1,j−1)         v=(i+2,j+3)
```

The edges pu, qv and uv are present. A meeting on either of the other indexed rows would equal u or v by matching uniqueness, creating a triangle. Thus only the single spare row can be used each time.

```
(0,0)   (1,2)   (2,4)   (3,1)   (0,3)
```

Successive meetings share a cell with only one neighbour on the spare row. All four meetings coincide. The first and last cells already share row point zero, a contradiction.

# 19   At most two complete types per vertex

At a support vertex x take the six incident support edges as positions. Join two when they occur in a common claw of the colour. With either edge as base, its partners are exactly its active rows.

Every position has at least four partners. With just three the row links form a triangle carrying one propagated column permutation. At most five columns give weight at most fifteen, excluded here.

A complete twenty has four partners, pairwise joined since each row link gives the corresponding claw. Two linked complete twenties would lie in a clique of five formed by the first and its partners. Neither could meet the sixth position, leaving it at most three partners.

Thus these positions are independent and there are at most two. Twenties account for at most a third of E and the others weigh at least twenty-two.

```
3W ≥ 64E
```

# 20   Charging the long ends

Still with no twelves, now allow any support order. Let L and J count fifteens and eighteens. Each designates three receiving edges at its long end. Study 874, Sections 11–13 give respective receiver floors of twenty-five and twenty-four. No receiver is itself a source.

At one end of a receiver of weight w let u and v count the two source types. A fifteen uses ten labels on its row and an eighteen uses twelve. A grid edge can supply at most one source at this end because the other partner on its claw weighs at least twenty-four.

```
10u + 12v ≤ w      u > 0 ⇒ w ≥ 25
2(10u + 3v) ≤ 7w − 135
```

The last line follows directly for w≥27. At twenty-five and twenty-six we have u+v≤2. At twenty-four only v is possible and it is at most two.

# 21   Two mean weight inequalities

Write g for the number of distinct receivers, m for their total weight. The R remaining edges that are neither sources nor receivers weigh at least twenty. Sum Section 20 over both ends of each receiver. Each source contributes three times.

```
135g + 30L + 9J ≤ 7m
18J ≤ m          24g ≤ m
E = L + J + g + R
W ≥ 15L + 18J + m + 20R
7W ≥ 135E
```

For L=0 we have m−20g≥m/6, giving W≥20E+J. Now mark all 5a distinct edges at fives. A marked edge other than an eighteen or a receiver weighs at least twenty-one.

Indeed both types of twenty require at least four rows. At degree five all four are used with no spare row. Study 873, Sections 10–11 exclude both cases.

# 22   From 760 to 810

For L=0 at least 5a−J−g marks fall among the R edges. Using m−21g≥m/8≥9J/4 yields

```
W ≥ 20E + 5a − 3J/4
W ≥ 20E + J       ⇒       7W ≥ 140E + 20a
```

If L>0 then s≥43 by Study 874, Section 12. Thus E≥126 and 7W≥135×126, giving N≥810.

If L=0 and E≥121 then W>2400. Otherwise s≤41. For a>0, Section 16 gives E>3s so only s=39 remains. Substituting a≥15 and E≥118 gives 7W≥16,820>16,800.

If a=0 then s≤40. Section 19 gives 3W≥64×117, again W>2400. Since W=3N and ten divides N, including Section 13 gives N≥810 in every open component.

# 23   The local problem at thirty-nine

Independently, take an open colour on a pentagon a,A,x,B,b. Suppose aA and bB both weigh fifteen with long ends at a and b. Study 878 gives w(ab)≥39. Assume equality. At base ab use A and B as row and column zero, with x at (0,0).

Use Study 878, Sections 4–11. Original indices are modulo five and external ones start at five. The first line and its transpose belong to the colour. The second consists of host edges of other colours.

```
(4,j) → (0,j+1) → (1,j+2)
(1,j) — (4,j+2)       (i,1) — (i+2,4)
```

Row and column zero are exhausted. The crossing cells (1,4) and (4,1) each have an extra neighbour with both indices external. These neighbours are distinct. At least one direction therefore has two or more external positions.

# 24   Three external positions

Use local notation through Section 29. A row total sums the cell degrees of the colour there. Write s,t,d,u for the totals at rows 1,4,2,3. Let H sum the external row totals. Totals are even.

```
78 = 10 + s + t + d + u + H
s,t ≥ 14     d,u ≥ 10     H ≥ 12
```

If both inner rows cost ten, two external columns cost at least ten each by Study 878, Section 10. The remaining 58 in the column direction force both inner columns to cost ten and both outer ones fourteen. The latter must cost at least sixteen by Study 877, Section 15.

Thus d+u≥22 and H≤18. Three external rows must each cost six, with two links of weight three. Also s=t=14 with inner costs ten and twelve.

The inner ten has two chain links of weight five. Its neighbouring fourteen pays five to row zero and five to the ten, leaving four for external links by the tight rule below. Threes cannot give four. Both directions thus have at most two external positions.

# 25   Row accounting

Write a,m,b for the three link weights along 1→2→3→4. Put z,y on 2 to 4 and 3 to 1. Write g,h,e,f for the weights from 1,4,2,3 to external rows. The five original matches between rows 1 and 4 have a different colour. At most two external columns remain, too few for a cycle.

```
s = 5+a+y+g       t = 5+b+z+h
d = a+m+z+e       u = b+m+y+f
a,m,b ≥ 4         g,h ≥ 3
H − g − h − e − f = 0 or ≥ 6
```

The last line counts internal external-row links twice. Each optional z,y,e,f vanishes or is at least three. If z+e=0 then a=m since every arc needs its reverse in the other link. Likewise on the right.

At H=12, Study 878, Sections 7–8 give divisibility of g,h,e,f by three. Each is at most six since there are either two sixes or a single row with at most six usable columns.

# 26   Choosing the direction and the two ends

An outer line of total fourteen is tight. If one direction has no tight line take it as rows. Otherwise Study 878, Sections 11–14 give a unique tight line of the same sign in each direction. Choose a direction with two external positions as rows and reflect both coordinates to make row 1 tight.

The tight rule uses just the fourteen units of its line. When row 1 is tight we have a+g=9 and y=0. The first chain cycle and the external cycle follow, with X external. Equal signs exclude k=1 so a is five or six.

```
X, 4, 0, 1, …, k        k, …, 3, 4, X
```

All three forward permutations contain 4→0→1. Track the successor of 1 and predecessor of 4. The first map has external predecessor, the last has external successor. At weight at most six the specified cycle takes at least four places and no second cycle fits. Its two tracked entries coincide exactly at weight four.

# 27   Two exclusion rules

The link from row 2 to 4 cannot use columns 1 and 4. The match (2,1) to (4,4) has another colour, so a permutation of our colour cannot leave 1 or enter 4. A union of cycles has identical source and target sets. The same holds from row 1 to 3.

Thus when e=0 the first two chain links alone must balance arcs at 1 and 4 in row 2. Their tracked entries agree separately. In particular weights four and five cannot meet there. The last two obey the same rule if f=0.

At a=4 the cycle is 4,0,1,X. Row 1 sends 2→1 to row 0 and X→4 to row 2. Hence 1→2 and 4→X must both go to external rows. Their four endpoints cannot fit in one triangle.

```
a = 4 ⇒ g ≥ 4        b = 4 ⇒ h ≥ 4
```

# 28   Auditing nine records

Before the tests of Section 27, Sections 24–26 give the following records. Keeping each of y,f and e separate avoids losing external links.

```
    s  t  d  u  H    a b m    z y e f    g h
1  16 16 12 12 12    4 4 4    4 4 0 0    3 3
2  16 16 12 12 12    5 5 4    0 3 3 0    3 6
3  16 16 12 12 12    5 5 4    3 0 0 3    6 3
4  16 16 12 12 12    5 5 4    3 3 0 0    3 3
5  14 16 10 14 14    5 5 5    0 0 0 4    4 6
6  14 16 14 10 14    5 5 5    0 0 4 0    4 6
7  14 16 14 10 14    6 5 5    3 0 0 0    3 3
8  14 16 12 14 12    6 5 6    0 0 0 3    3 6
9  14 16 12 12 14    6 6 6    0 0 0 0    3 5
```

Enumerate m,a,b from four to fourteen, optional terms from zero to ten and outer totals from fourteen to twenty. The bounds d,u≤18 make these ranges sufficient. Compute d,u,H,g,h by the equations and filter.

For instance with neither outer row tight and d=10,u=14, H=12 and m=5. Then h=11−b is three or six. At b=8 one unit cannot be allocated. At b=5 four remain. Divisibility of f by three forces y=4, giving g=2.

# 29   Excluding thirty-nine

Row 1 violates the triangle restriction and rows 2–4 violate the endpoint test of Section 27. All remaining records have two external rows.

Records 5 and 6 have external totals six and eight. A six has two links of three. An eight has at most four active cells so each link costs at most four. Three links cannot fit, hence it has two fours. The sum h cannot be six.

In records 7 and 9 the first map 4,0,1,2,3,X sends 1 to 2, while the last sends 1 outside. Since e=f=0, Section 27 requires agreement.

In record 8 the first two maps agree. The last is 4,0,1,Y,Z with Y external. It shares at most three directed arcs with the middle one. Opposite arcs would duplicate an outgoing arc at row 3. Otherwise at least 6+5−3 undirected edges are needed, costing sixteen against fourteen.

```
(15,15)     ⇒     w(ab) ≥ 40
```

# 30   Global threshold and remaining gap

The P closed components have ten states apiece. By Section 22 the others each have at least 810. Combining with the incidence upper bound from Study 878 gives two separate estimates.

```
800 P ≥ 810 c − 2,662,660,000
33,840 P ≥ 2,400 I − 1,139,812,128,000
P = 0    ⇒    c ≤ 3,287,234    and    I ≤ 474,921,720
```

Strictly exceeding either cap forces a copy. The component threshold falls from 3,503,501 to 3,287,235. At a double-fifteen receiver of weight at least forty one may pay thirty per label. This does not change the displayed incidence cap.

The lower bounds of Sections 5 and 8 remain compatible with zero copies. In particular c=1, I=B and N=T satisfy these numerical conditions. A further restriction on concentration of far pairs in one colour is needed.

# 31   Independent checks

The script examples.py enumerates the records of Section 28 and checks the exclusions of all nine. It also checks twenty cyclic meeting paths and all 76 labelled simple graphs of minimum degree four on six positions.

As a small-graph test we use the degree-seven construction of Study 870. We check the far matrix entrywise and recover Petersen copies by both pairings. The numbers of unordered pairs of distinct edges grouped by common support count are

```
common supports       1        5       15
edge pairs        7,875    6,300    1,050
```

Nine sample families from the 525 supports also obey the degree-three omission bound of Section 10. This tests common counting rules. The two host degrees have different parameters.

The separate check.py tests receiver payments, integer support restrictions, numerical thresholds and axiom reports.

# 32   Formal scope

P879.lean uses Std in Lean 4.19.0. On explicit matching and row data Receiver checks the obstruction to a third external row, the permutation endpoints, arc intersection, case analysis and the floor of forty.

Support checks meeting propagation, part of the claw constraints, receiver sums and the deductions of 117 and 810 from support records. Global sums lists of components and proves cover counts, the integer square identity, capacity bound, omission coefficients and the example at one hundred thousand.

The passage from a Moore graph to the records remains on paper. This includes support classification, spectral decomposition at order 38, extracting endpoints and arc budgets, orienting tables, assigning far pairs, deriving matrix moments and counting omission witnesses. The radical and monotonicity argument is also on paper.

## Inputs from the series

Studies 872–875, 877 and 878. Reproduction instructions are in the accompanying README.
