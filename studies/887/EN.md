# Neighbourhoods of closed rectangles and matching completion

*Study 887   ·   Simultaneous intersections at a single rectangle*

Zijia Zhang  ·  2027-01-01  ·  Working paper, not peer reviewed

Research, writing and formalization assisted by ChatGPT.

Assume a degree-57 Moore graph of diameter two without a Petersen copy. On one base edge call two closed rectangles partners when they meet in a cell and differ in both their row sets and their column sets. We count the six types of Study 886.

A rectangle has at most 882 partners. At most eighteen share ten or more cells and at most eight share thirteen or more.

If every pentagon has the minimum number of long positions and claw periods are at most six, at least 22,360 rectangles have at least 41 partners each. The number of distinct partner pairs is at least

```
2,075,664,500
```

Study 886 required one rectangle with eleven partners. The bounds still leave room for the zero-copy case.

# 02   The base and its matchings

The host has 3,250 vertices, degree 57 and no triangles or quadrangles. Distinct nonadjacent vertices have a unique common neighbour. For an unoriented edge xy take the other neighbours of x as rows and those of y as columns. Write p(r,c) for the common neighbour of row r and column c.

The short-cycle exclusions make all cells distinct and outside the two endpoint neighbourhoods. This accounts for every vertex.

```
2 + 2 × 56 + 56² = 3,250
```

Each cell has 55 neighbours in the grid after removing its row and column vertices. They avoid its row and column and cannot repeat a row or column. Thus every other row and column must occur exactly once. We will need this completeness.

# 03   An edge determines its rectangle

Choose cyclic orders of distinct rows and distinct columns. A closed rectangle has the following simultaneous step at every crossing. Reversing both orders gives the same object.

```
p(rᵢ,cⱼ) ∼ p(rᵢ₊₁,cⱼ₊₁)
3×5     4×5     4×6     5×5     5×6     6×6
```

We allow transposed sizes. Given an oriented grid edge, the matching between its rows determines the entire column cycle, and the matching between its columns determines the row cycle. Two distinct rectangles on this base cannot reuse a grid edge.

We count only the six types above. Each rectangle carries its base. Let A be total area, Y the number of unordered partner pairs and d(F) the number of partners of F. Let H be the area-weighted degree sum.

```
H = Σ area(F) d(F)
```

# 04   Which labels does a meeting use?

Once two rectangles intersect, they cannot share an undirected step in their row cycles. Start the step in any common column. The matching to the next row is unique, which would repeat a grid edge. The column argument is identical.

At a cell in m rectangles, each rectangle contributes two neighbouring rows and two neighbouring columns. All 2m rows are distinct, as are all 2m columns.

Fix one rectangle and one of its axes of size n. The other rectangles at this cell can only use internal labels outside the current label and its two neighbours. Just n−3 remain. If q others have this exact axis set then

```
2(q+1) + 1 ≤ n ≤ 6          q ≤ 1
```

# 05   Why at most twenty-six per cell?

The pentagon through a cell visits x, r, p(r,c), c, y. Moving two steps at a time around it and matching the outside neighbours gives a permutation of the 55 labels at x. Its labels are the rows other than r.

Let u and v be the previous and next rows in a rectangle at this cell, and b its next column. Label v traverses the points below to reach u. Reversing the two orders gives the transition back.

```
v    p(v,b)    b    p(r,b)    p(u,c)    u
```

Each rectangle therefore occupies a distinct transposition. A fixed point would close a second pentagon in star order. The two pentagons and five joining edges give Petersen. See Study 875 §5 and Study 886 §16. At least three of the 55 labels lie outside transpositions.

```
m ≤ 26
```

# 06   Three remaining rows cannot all stay inside

Fix a six by six and label each axis in its cyclic order starting at the chosen cell O = (0,0), modulo six. Two neighbours of O are (1,1) and (5,5).

Suppose all neighbours of O in rows 2, 3 and 4 stay in the rectangle. Their columns a, b and c must use 2, 3 and 4 exactly once. Existing diagonal edges give two-step paths to (2,2) and (4,4) and a three-step path to (3,3) from O.

So a cannot be 2 and c cannot be 4, by triangles. If b is 3 we have a quadrangle. Only two assignments remain.

```
(a,b,c) = (3,4,2)   or   (4,2,3)
```

# 07   Both assignments force triangles

The first assignment joins O to (2,3) and (3,4), already adjacent by a diagonal step. The second joins O to (3,2) and (4,3), also adjacent. Solid lines show existing edges and dashed lines the assumed adjacencies.

Thus at least one of the three remaining rows needs an outside column. By transposition at least one remaining column needs an outside row. This applies at every cell.

Only neighbour allocation and the short-cycle exclusions enter this step.

# 08   An absolute bound on the whole family

Call a partner a singleton here if its only common cell with the fixed rectangle is this cell. Both its incident edges use outside rows and outside columns. Section 7 reserves at least one outside column for an internal row.

There are fifty outside columns for a six by six. The number s of singleton partners here satisfies

```
2s + 1 ≤ 50          s ≤ 24
```

Write T for the sum of intersection sizes with partners and U for the number of singleton partners. Every partner contributes at least once and each cell has at most 25 other rectangles.

```
2d(F) ≤ T + U ≤ 36 × (25+24) = 1,764
```

Hence d(F) is at most 882. The other five types have area at most thirty and give the direct bound 750. This needs no minimum assumption on pentagons.

# 09   The cost of a large intersection

Fix an a by b rectangle F. A second rectangle has dimensions u and v, with h common rows and k common columns, thus hk common cells. For partners both h and k are at most five.

In the second row cycle each of the h common labels has a successor. At most u−h successors are outside, so at least e(u,h) row steps stay among common labels.

```
e(u,h) = max(0, 2h−u)
```

Each such step uses a neighbouring row at both of its endpoint rows for every common column. We count the starting and ending cells separately, regardless of the column shift. Likewise for columns.

```
row cost ≥ 2k e(u,h)       column cost ≥ 2h e(v,k)
```

# 10   Two budgets per rectangle

The constraints of Section 4 apply simultaneously at each cell. For a fixed rectangle add the internal neighbouring rows and columns used by its partners. Even partners intersecting each other cannot occupy the same label at the same cell twice.

```
Σ 2k e(6,h) ≤ ab(a−3) ≤ 108
Σ 2h e(6,k) ≤ ab(b−3) ≤ 108
```

Substituting six for u and v can only lower the cost. For hk at least ten the combined cost is at least twelve. The arithmetic minimum is reached for three by four or four by three intersections.

Consequently at most eighteen partners share ten or more cells with F.

# 11   A threshold of thirteen cells

If hk is at least thirteen, only the three cases below remain. The columns give lower bounds on row and column costs.

```
h       k       row       column
5       3        24          0
3       5         0         24
≥4      ≥4       16         16
```

For counts l, r and t in the displayed order, both budgets must hold separately.

```
24l + 16t ≤ 108          24r + 16t ≤ 108
```

When t is zero the first two classes have at most four each. Otherwise addition gives 24(l+r+t) ≤ 216−8t, so the total remains at most eight.

In particular, eleven partners cannot each share at least thirteen cells with one rectangle.

# 12   A partial grid that cannot be completed

Take all vertices from Section 2 with the base edge, branch edges, cell-to-axis edges and a six by six. The 34 lines of seed.txt each give 25 three by fives.

Each line specifies a central cell and cyclic labels. The outside labels form two groups translated by the same offset modulo 25. Each new rectangle meets the central one only at its specified cell. See grid.py for the exact expansion.

The program checked 19,171 edges and 399,410 unoriented paths of length two. It found no matching conflict, triangle, quadrangle or Petersen copy. Each of 34 cells has 25 singleton partners, violating the completion condition in Section 8.

The program checks all claws centred at cells for a two-cycle after a lap around the three branches. Every Petersen copy meets a cell since deleting the cells leaves a tree.

Deleting the last translate in each group leaves 816 partners with the same local exclusions. Completion of this smaller table remains undecided here.

# 13   From cells to partners

Count across all bases. Cells retain their base edge, giving C cells. Write j for the number of three by fives among the m rectangles at a cell. Let D denote the weighted area in Study 886.

```
C = 92,625 × 56² = 290,472,000
A = Σ m          D = Σ (2m+j)          2A ≤ D ≤ 3A
```

Assign a weight w to each type. At each cell each rectangle contributes w once for each of the m−1 others. This includes meetings with an identical set on one axis, to be accounted for below.

Regrouping by unordered pairs, two rectangles F and G with an h by k intersection contribute exactly

```
(w(F) + w(G)) hk
```

# 14   Two sets of integer coefficients

The first set bounds H and the second bounds Y. Count p(n) for each internal neighbour used and q(n) for each other rectangle with the identical set on that axis. The length n belongs to the receiving axis.

```
type       35    45    46    55    56    66
w H        23    15    15    16    16    16
w Y        30    16    16    16    16    16
n           3     4     5     6
p H         8     8     8     7
q H         0     0     7     2
p Y         0     0    15     6
q Y         0     0     0     4
```

By Section 4 a rectangle F at one cell can account for at most B(F).

```
g(n) = (n−3)p(n) + q(n)       B(F) = g(a) + g(b)
```

Here a and b are the two dimensions of F. Numerical exploration of linear inequalities suggested the coefficients. Only integer checks are used in the proof.

# 15   The inequality for a single pair

Let F and G have a and u rows and b and v columns. For lengths n and m with intersection size s define the following charge, using brackets for indicators.

```
f(n,m,s) = 2p(n)e(m,s) + 2p(m)e(n,s)
                 + 2s q(n) [n=m=s]
J = k f(a,u,h) + h f(b,v,k)
```

By Section 9 every internal step occupies a slot at either endpoint in the other support. For identical axis sets both members pay q at every common cell. Thus J is at most the actual charge for this pair.

For partners set T = 4(ab+uv) in the first calculation and T = 288 in the second. For all other meetings T is zero. Both sets satisfy

```
(w(F) + w(G)) hk ≤ J + T
```

# 16   Why the finite test covers every meeting

On one axis the two cycles have at least e(n,s) and e(m,s) internal undirected steps on the s common labels. Section 4 forbids repeats, hence

```
1 ≤ s ≤ min(n,m)
2(e(n,s) + e(m,s)) ≤ s(s−1)
```

Put the shorter axis of the first rectangle along the rows. Use both orientations for the second and vary h and k independently from one to six. For every record satisfying these conditions on both axes substitute in the integer inequality of Section 15.

```
6 × 6 × 2 × 6 × 6 = 2,592
accepted     1,259       tight H     26       tight Y     39
```

Some records may be unrealizable. Both tests include them, so no exclusion of five by five intersections is required. Lean Price.tables and Python check.py perform the checks independently.

# 17   One example and the two totals

Take two six by six rectangles meeting in three by three. The arithmetic allows zero internal steps. In the first table the left side is 32 × 9 = 288 and T is also 288. The second table also gives equality. The figure marks alternate labels on both axes.

Sum over all unordered pairs meeting in a cell. Nonpartners give zero T. Each partner pair gives four times the sum of areas in the first table and a fixed 288 in the second.

```
Σ T₁ = 4H          Σ T₂ = 288Y
```

The figure illustrates an intersection count only. It makes no completion claim.

# 18   Eliminating the local multiplicity

Write w₀ for a single area weight, three on a three by five and two otherwise. For each type F and every 1 ≤ m ≤ 26, the two coefficient sets satisfy respectively

```
m (100w₀ + 161 + B(F)) ≤ m w(F)(m−1) + 2,800
m (171w₀ + B(F)) ≤ m w(F)(m−1) + 2,730
```

These are finite checks or minima of quadratics. Sum over the m rectangles at the cell and divide by m. The additive constant is then paid once per cell. An empty cell contributes zero to the left.

For example a six by six in the first table has B = 46 and w = 16. The first inequality has slack 16m²−423m+2800. Its integer minimum is five at m = 13.

Sum over the host. Section 15 bounds the w terms on the right. The B terms on the left cover all of J, leaving

```
100D + 161A ≤ 4H + 2,800C
171D ≤ 288Y + 2,730C
```

# 19   Input from pentagons and claw periods

Go once around the three branches of a claw by matching children. A k-cycle of the resulting permutation contributes 3k positions. R counts those of period at least seven. N counts unoriented hexagons, still under the no-Petersen hypothesis.

For each pentagon take five times the number of outside labels of period at least three. Sum to obtain L. Split each occurrence equally between the two claw periods at its ends. The first shares are L₃, L₄, L₅. Count both ends of grid edges with both periods at least seven in J₇.

Study 886 §13 gives the following input, retaining every nonnegative correction.

```
N = 2,662,660,000
E = 27L₃ + 18L₄ + 9L₅ + 8J₇
36N + E ≤ 6D + 16R + 54L
```

# 20   Allowing departures from the minimum

At least three labels on every pentagon lie outside transpositions. Write L₀ for the minimum total. K combines the departure from that minimum with the correction in Section 19 and may be negative.

```
L₀ = 15 × 58,094,400 = 871,416,000
K = 16R + 54(L−L₀) − E
168C ≤ 6D + K
```

Substitute into the second inequality of Section 18. At the pentagon minimum drop the favourable E to obtain the second line.

```
576Y + 57K ≥ 4,116C
12Y + 19R ≥ 24,907,974,000
```

Thus when L = L₀ and R = 0, at least 2,075,664,500 distinct partner pairs are necessary. Study 886 gave 1,065,064,000 for the same count.

# 21   When forty-one partners are necessary

If every rectangle has at most forty partners then H ≤ 40A. The first bound of Section 18 and D ≤ 3A give

```
100D + A ≤ 2,800C          6A ≤ 100K
168C ≤ 6D + K ≤ 18A + K ≤ 301K
```

Multiply the first inequality by six and use 6D ≥ 168C−K to get 6A ≤ 100K. Taking the contrapositive gives the following sufficient condition. One rectangle then has at least 41 partners, at least 23 sharing at most nine cells with it and at least 33 sharing at most twelve. The groups may overlap.

```
K ≤ 162,123,906
```

For L = L₀ it suffices that R ≤ 10,132,744. At R = 0 each exceptional pentagon adds at most 260 long positions. We may allow 11,547 arbitrary exceptions with all others minimal.

# 22   How many witnesses are required?

Return to L = L₀ and R = 0. Then K ≤ 0 and D ≥ 28C. Section 18 gives 4H ≥ 161A, so the area-weighted mean partner count is at least 40.25.

Let Z count rectangles with at least 41 partners. Each other rectangle contributes at most forty times its own area to H. Section 8 limits the excess from every rectangle reaching the threshold.

```
H ≤ 40A + 36(882−40) Z
A ≥ 28C/3 = 2,711,072,000
121,248 Z ≥ A          Z ≥ 22,360
```

Each such rectangle satisfies both small-intersection bounds of Section 21. Rectangles carry their bases and can have partners in common.

# 23   Scope of verification

Lean 4.19.0 recompiles the 70 theorems of Study 886 and checks 41 new declarations. Grid.noInner uses neighbour uniqueness, diagonal edges and short-cycle exclusions to rule out three simultaneous internal matches. Shared.ceiling applies this to a six by six.

Price.tables and Price.lines check the two sets of coefficients. Main.trade, robust and many combine the previous counting theorem with records grouped by cell, meeting pair and fixed rectangle.

Constructing the records from the graph, identifying the three groupings and justifying the earlier graph inputs remain paper arguments. An independent program checks Section 12. See README.md for exact interfaces.

# 24   What remains and how to reproduce

The degree floor of 41 and ceiling of 882 leave a substantial gap. Many singleton intersections can pass partial checks. A complete graph must still match all unused rows and columns simultaneously at every cell.

The next question is whether reciprocal matchings can use the remaining outside columns simultaneously when several cells have few available. Section 7 reserves one outside column without comparing choices across cells.

After extracting the archive, the first command checks axiom reports and enumerations. The second compares the rendered page digests for both languages as well.

```
sh replay.sh
PAGES=1 sh replay.sh
```

A positive global lower bound for the number of Petersen copies remains unproved here.
