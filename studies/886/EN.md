# Order changes and overlapping rectangles

*Study 886   ·   Two counts at a grid cell*

Zijia Zhang  ·  2027-01-01  ·  Working paper, not peer reviewed

Research, writing and formalization assisted by ChatGPT.

Suppose a Moore graph of degree 57 and diameter two contains no Petersen copy and each pentagon permutation has one three-cycle and 26 transpositions. Let R count claw positions of period at least seven and G count the six types of closed rectangles in Study 885. We prove

```
R + 27G ≥ 3,049,956,000
R + 24G ≥ 2,711,072,000
```

The second estimate raises the earlier floor of 968,240,000 by a factor of 2.8. If R vanishes at least 112,961,334 rectangles are necessary.

In that case at least 1,065,064,000 distinct pairs on common bases must share cells with both row sets and column sets changed. A pair counts only once. At least one rectangle must meet eleven distinct partners.

We have not excluded every zero-copy case.

# 02   Hypotheses and units

The host is simple on 3,250 vertices and regular of degree 57. Distinct nonadjacent vertices have one common neighbour, with no triangles or quadrangles. P counts Petersen copies by vertex set. The global counts below assume P zero. We use the pentagon equality hypothesis only where indicated.

Add the common neighbours of the three opposite pairs of each unoriented hexagon as tips to obtain a state. The original hexagon is its core. Each core vertex with its three neighbours in the state gives a claw.

The three neighbours are branches at the centre, with 56 children per branch. Adjacency matches the children of distinct branches perfectly. A k-cycle of a lap through three branches is a face with 3k claw positions.

```
N = 2,662,660,000         6N = 15,975,960,000
```

Each state contributes six positions. See Study 872, Sections 2 and 8–10.

# 03   Long positions and reversing branches

For each core edge take the three-edge arc centred there and the tip joining its ends. This gives a pentagon. Match the outside labels in star order. Count the core-edge occurrence as long for pentagon period at least three, with total L.

Give each end of a long edge half a unit. L₃ through L₆ are the shares of claw periods three through six. L₇ combines all claw periods of at least seven.

```
L = L₃ + L₄ + L₅ + L₆ + L₇
```

On a side of a face identify the two branches by their direct matching. Each arc via the third branch has a unique reverse via another branch. List these reversing branches in a circular word.

A constant word gives a full mate. Changes over side words give exactly the shares above, by Study 883, Sections 5–6 and 14. For uₖ nonconstant sides of period k,

```
2uₖ ≤ Lₖ       (k = 3,4,5,6)
```

# 04   Two orders at one base edge

Fix a host edge xy. Rows are the neighbours of x other than y and columns the neighbours of y other than x. Cell p(r,i) is the common neighbour of row r and column i. A grid edge gives one step of a column permutation π and a row permutation σ.

```
p(r,i) ∼ p(s,j)     ⇔     πᵣₛ(i) = j     ⇔     σᵢⱼ(r) = s
```

Count an unoriented grid edge once per endpoint of its base. From x the local period is that of π and the opposite period that of σ. They exchange roles at y. See Study 882, Section 5 and Study 885, Section 4.

Each period-k face offers three base readings of k grid edges each, accounting once for all 3k positions.

# 05   Recording opposite orders on a cycle

Take a local cycle of length h between three and six. Orient the row pair. At each column step i to j record the entire directed cycle of σᵢⱼ containing the chosen row arc. Equality requires the same row set and cyclic order up to rotation.

Keep the order for opposite periods at most six, calling it a short order. Replace longer orders by a star. A word constant in a single short order gives a matching edge advancing simultaneously on both cycles at every cell of their product.

```
p(rₜ,iⱼ) ∼ p(rₜ₊₁,iⱼ₊₁)
```

This is a closed rectangle. The base and any of its grid edges determine both cycles, hence the rectangle. Conversely all row and column steps of such a rectangle yield constant short words. We retain even an all-star word for the boundary count.

# 06   Separating the closed rectangles

Both dimensions now lie between three and six. Diagonal steps give a triangle or quadrangle for three by three or four by four. In three by six a diagonal hexagon has opposite cells in the same row. The three row vertices and the centre complete Petersen.

Write a for the three by four count. The other six types, counted once by base and matching edge set, total G. The table gives each contribution to area A, weight D and number S of local positions of periods five or six. We use the same letters for the totals.

```
           3×5    4×5    4×6    5×5    5×6    6×6
A           15     20     24     25     30     36
D           45     40     48     50     60     72
S           15     20     24     50     60     72
```

Each rectangle gives twice its area in positions. The extra fifteen for three by five covers part of the separate three by four contribution.

# 07   One special branch per period-three face

A three by four gives three faces at its period-four end. Label via base branch A. Transfers around B, C, D add one modulo four. Relabelling via B leaves the same rule in one orientation on the other three branches since three equals minus one modulo four.

Thus each such four-face meets threes on all three arms. If two arms of a three-face meet such rectangles, take a window with both in the core. This gives three alternating threes, forcing a triangle among the auxiliary vertices of Study 881, Section 7.

Write M for period-three positions. At most one arm per three-face gives 12a ≤ M/3. The figure shows the four-branch shifts.

# 08   Weighting the remaining cycles

Section 7 uses the branch argument of Study 883, Sections 10–11 and the alternation restriction of Study 881, Section 7. A three-face has nine successive windows. The three grid steps at a single arm belong to one cycle, so contact on that arm includes all three.

Let M₀ be the remaining period-three positions after removing the rectangles of Section 6 and let b count the three by fives. Then

```
M = M₀ + 12a + 15b          36a ≤ M
24a + 2A ≤ M₀ + D          D = 2A + 15b
```

Give each remaining short cycle weight six if its local period is three, and h otherwise. Their total F counts M₀ once extra. Adding back the positions of local period at least seven gives

```
6N ≤ D + F + R
```

# 09   A local inequality at order changes

On the word in Section 5 inspect both letters at every change. Each nonstar contributes one short end to B. Write t for boundaries between stars and short orders, p for stars and p₃ for p when h is three, zero otherwise. Let f be the cycle weight.

```
6f ≤ 9B + 8p + 4p₃ + 5t
```

With only short orders the word is nonconstant, so two changes give B at least four. In a mixed word B and t are at least two and p at least one. In either case the right side is at least 36.

With all stars p = h. At three the right side is 36. For h at least four, 8h suffices. If only periods five and six are weighted, we can drop the term 4p₃ as well.

# 10   Charging short ends to unpaired sides

Transpose the base and view a short order as a row cycle between two columns. The initial and final columns correspond to two sides of that face. If the side at the initial column is fully paired, the preceding column step must advance on the same row cycle at the given row arc.

For column step i to j and row arc r to s, let t reverse the arc on the side x, i. Then σᵢₜ(s) = r, so πᵣₛ(t) = i. This identifies t as the preceding column. A full mate gives agreement of σₜᵢ and σᵢⱼ on the entire cycle. The terminal end works the same way. Thus every short end at a change uses an unpaired side.

Fix one unpaired side. Each of its two branch readings has k arcs, each identifying a grid edge and a specified end. Choosing orientations cannot reuse this same end.

```
Σ B ≤ 2(3u₃ + 4u₄ + 5u₅ + 6u₆)
Σ B ≤ 3L₃ + 4L₄ + 5L₅ + 6L₆
```

# 11   The cost of crossing to a high period

At a mixed boundary read from the star side. The opposite cycle has length k ≥ 7. On one of its sides use the reversing word of Section 3. A run of one branch means that the neighbouring matching reverses a consecutive segment.

If the adjacent letter is a short order, the relevant cycle of the reversing branch has length j at most six. A run of j arcs would close in the reversing cycle before the original cycle returns. The entire run therefore has at most j−1 arcs.

All reversed arcs of the run are consecutive in one cycle. A constant side cannot face a short order. A nonconstant circular word has as many runs as changes, and there are two base readings per side. Within one reading each arc of the run fixes a grid edge and the end used, so it accounts for at most one mixed boundary.

```
Σ t ≤ 2 × 5L₇ = 10L₇
```

# 12   A further restriction on threes

On a face with k ≥ 7 write the children as vᵢ, with parents repeating every three steps. Let Dᵢ be the parent of the common neighbour of vᵢ and vᵢ₊₄. By Study 883, Sections 3–7, the count m of positions opposite threes and the long share ℓ satisfy

```
m = Σ [Dᵢ = Dᵢ₊₁]        ℓ = Σ [Dᵢ ≠ Dᵢ₊₃]
```

The three entries Dᵢ, Dᵢ₊₄ and Dᵢ₊₈ cannot agree. Successive meetings would share both parent and child and hence coincide. The distinct siblings vᵢ and vᵢ₊₁₂ would then have a second common neighbour.

There are at most 3k/2 equalities at stride four. Every other agreement in m forces a change from Dᵢ₊₁ to Dᵢ₊₄. Summing and switching ends yields

```
m ≤ 3k/2 + ℓ              2Σ p₃ ≤ R + 2L₇
```

# 13   The global inequality

Write J for endpoint occurrences where both periods are at least seven, counting such an edge twice. All other high-period positions become stars on exchanging endpoints.

```
Σ p = R − J
```

Combine Sections 8–12. On multiplying 6N by six, the star term gives 8(R − J), the extra charge for threes at most 2R + 4L₇, and mixed boundaries at most 50L₇.

```
36N + 8J ≤ 6D + 16R + 27L₃ + 36L₄
                        + 45L₅ + 54L₆ + 54L₇
```

Equivalently, keep the following nonnegative terms together as E.

```
E = 27L₃ + 18L₄ + 9L₅ + 8J
36N + E ≤ 6D + 16R + 54L
```

This inequality does not require the minimum on every pentagon.

# 14   The minimum pentagon case

When P is zero the 55 outside labels of each pentagon have no fixed point. At least three lie outside transpositions. At the minimum each of the 58,094,400 pentagons has one three-cycle and 26 transpositions and gives fifteen long positions, three labels at each of five starting points.

```
L = 871,416,000           6N − 9L = 8,133,216,000
6D + 16R ≥ 48,799,296,000 + E
```

Using D ≤ 72G, divide by sixteen and then use nonnegativity of R to obtain

```
R + 27G ≥ 3,049,956,000
R + 24G ≥ 2,711,072,000 + R/9
```

If R vanishes at least 112,961,334 rectangles are needed and one of the 92,625 bases carries at least 1,220. Further exclude period five and denote counts by dimensions. Then

```
2G₄₆ + 3G₆₆ ≥ 338,884,000
```

# 15   Upper bounds for reversed starts

As in Study 884, Xᵣ counts directed starts with r consecutive steps reversed by one branch, visiting at least five distinct labels. Wrapping is allowed. Each nonconstant word of period five or six loses at least four four-step starts and all eight-step starts.

Count only local cycles of periods five and six in Section 9, dropping 4p₃. The closed contribution is S. Keep uₖ in Section 10 until after subtracting lost starts and then apply 2uₖ ≤ Lₖ.

```
6X₄ + 8J ≤ 6S + 14R + 27L₃ + 36L₄
                           + 33L₅ + 42L₆ + 50L₇
6X₈ + 8J ≤ 6S + 14R + 27L₃ + 36L₄
                           + 30L₅ + 36L₆ + 50L₇
```

In particular if R vanishes we obtain the following bounds. Stronger exclusions still require control of S.

```
X₄ ≤ S + 7L              X₈ ≤ S + 6L
```

# 16   Neighbours available at a cell

From now on count only rectangles in G. A cell carries its base, so the same host vertex at different bases is counted separately. The number of cells is C.

```
C = 92,625 × 56² = 290,472,000
```

Each rectangle at a cell uses two adjacent rows and two adjacent columns. Repeating an adjacent row repeats the unique matching edge from that cell to the row, hence repeats the entire rectangle. The same applies to columns.

The two neighbouring rows form a transposition in the cell's pentagon permutation. By Study 875, Section 5, a step to the next row uses a column transition whose predecessor into the current row is the previous row. Reading backwards exchanges their roles.

With P zero a cell carries at most 26 rectangles. Thus A ≤ 26C and G ≤ 503,484,800.

# 17   Repeating both sets forces a quadrangle

If both sets agree, the two row cycles share no unoriented edge and neither do the column cycles. At size three or four there are too few neighbours. At size five or six number by the first successor F and write Q for the second.

On five points Q steps by two or minus two. On six it must cross parity, so rotate to Q(0) = 3. Then Q(5) is one or two and Q(1) is four or five. Take i = 5 if Q(5) = 2 or i = 0 if Q(1) = 4. The remaining combination would swap one and five. Thus in both sizes at some point

```
F(Q(i)) = Q(F(i))
```

Choose such a row and column independently. The paths below have distinct middles and the same endpoint, different from the start.

# 18   At most twenty shared cells

Even a single common cell forbids any shared undirected row or column step between distinct rectangles. For a shared row step, start at its first row in any common column. This would reuse the unique matching edge.

When both sets change, each intersection has size at most five. More than twenty shared cells requires five by five. Each axis must then have a cycle of length six in at least one rectangle.

If one rectangle is six by six, number both axes by its orders. The other cycle traverses the five common points consecutively. It avoids unit steps in either direction and cannot stay in one parity class of three. Thus a step of three exists on each axis. Together they form a chord across three diagonal steps in the first rectangle, giving a quadrangle.

The remaining sizes are five by six and six by five. On each five-cycle the other path is 02413 or 03142 after rotating the start to zero. Its arrows at zero and one commute locally with adding one. Section 17 again gives a quadrangle.

# 19   Counting overlaps at one cell

At a cell let m count rectangles and j count those of size three by five. Let q count unordered pairs and z count pairs with both sets different. The lower-case z is local to the cell.

At most two rectangles can use the same row set of size n since each uses two distinct neighbours and only n−1 are available. At size four or below at most one can. The same holds for columns. A three by five has at least one side unavailable for repetition.

```
2q = m(m−1)          2(q−z) ≤ 2m−j
```

Substitution gives the integer bounds below. For the first use (m−8)(m−10) ≥ 0 except at nine. There q is 36 and z is at least 27 plus j/2 rounded up.

```
8(2m+j) ≤ 3z + 120          12m ≤ z + 91
14m + (2m+j) ≤ 2z + 90
```

# 20   Removing repeats by rectangle type

Sum z over cells to get Z. Let Y count distinct unordered pairs by base, with different row sets, different column sets and at least one common cell. Section 18 gives Z ≤ 20Y.

Mark every three by five. A pair with one mark shares at most fifteen cells by area. For a pair with two marks consider the directions of their three-label axes.

When aligned, the two triangles have at most one common label since two would share an undirected step. The distinct five-sets share at most four labels. When crossed, a triangle and a five-cycle have at most two common labels since any three vertices on a five-cycle include neighbours. Both cases give at most four cells.

```
marks                 0      1      2
shared cells         20     15      4
weight per cell       3      4     15
```

With these weights each distinct pair contributes at most sixty in total.

# 21   Over a billion pairs in the zero-R case

Among the z pairs at a cell let i count marked ends and v count doubly marked pairs. A marked rectangle loses at most one partner to a common set, so i ≥ j(m−2) and 2v ≥ j(j−2). Write d = 2m+j.

```
w = 3z + i + 10v          w ≥ 19d − 312
```

Substitute these estimates and the bound on z from Section 19. Put x = m−13 and y = j−2. Then 2(w−19d+312) is bounded below by the following nonnegative integer.

```
2x(x−1) + (x+y)(x+y−1) + 8y(y+1) + y²
```

The cell sum of d is D. Assume minimum long counts on all pentagons from here on. Substitute the bound from Section 14 to obtain

```
19D ≤ 60Y + 312C          45Y + 38R ≥ 47,927,880,000
```

Now also set R = 0. Then Y ≥ 1,065,064,000. Since D ≥ 28C and D ≥ 40G, we have 2Y > 10G. One rectangle meets at least eleven distinct partners. As d ≤ 78 and d ≤ 27 for m ≤ 9, at least 5,695,530 cells carry ten or more rectangles.

# 22   Only four by six and six by six

Further assume no period five. Then D = 2A and A is at least 14C, giving an average of at least fourteen rectangles per cell. The cap of 26 forces at least 22,344,000 cells with fourteen or more.

```
Z ≥ 12A − 91C ≥ 22,366,344,000
Y ≥ 1,118,317,200           13G < 2Y
```

The last inequality also uses 24G ≤ A. Some rectangle must therefore meet at least fourteen others differing in both supports.

At each cell list the other rows and other columns of all incident rectangles, keeping the two axes separate. Every rectangle gives at least eight labels and at most 110 different labels are available per cell. Repeated entries total at least

```
8A − 110C ≥ 580,944,000
```

# 23   Independent computations and controls

With high periods written as stars and short orders named by first appearance, check.py tests the circular words of lengths three through six and the integer bounds for all 378 local parameter pairs m, j.

examples.py fixes the first order and enumerates remaining directed orders, checking common neighbours directly. The 64 equal-support inputs and 11,236 inputs changing both sets with five common labels per axis all contain short cycles. These are enumeration inputs counted before quotienting by isomorphism.

Two rectangles meeting at just one cell pass the local short-cycle check. Rebuilding the 54 designated bases of Study 884 gives 108 four by six and 432 six by six rectangles occupying 18,144 distinct cells counted with their bases.

# 24   Scope and the remaining question

P886.lean uses the Lean 4.19.0 standard library to check 70 theorems. They include circular word costs, truncation on long runs, local quadrangle obstructions, aggregation and distinct-pair bounds. Independent programs run separately.

Deriving the orders from the host, assigning boundaries to sides, the three by four branch restriction and cell incidence correspondences still use paper arguments. The verification notes list the inputs. Run the following in the archive. The second command checks pixel digests for all 48 pages.

```
sh replay.sh
PAGES=1 sh replay.sh
```

It remains to bound simultaneous compatibility with several partners. A pair meeting at one cell does not ensure realization of a whole neighbourhood. This study leaves positivity of P open.
