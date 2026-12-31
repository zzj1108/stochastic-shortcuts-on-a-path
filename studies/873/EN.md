# Edge balance and pentagon parity for hexagon flips

*Study 873   ·   Matching orbits across endpoints and components*

Zijia Zhang  ·  2027-01-01  ·  Working paper, not peer reviewed

Research, writing and formalization assisted by ChatGPT.

Let G be a hypothetical Moore graph of degree 57 and diameter two. Write F for the flip graph on hexagons of Study 872. Each Petersen copy gives a component of order ten and conversely. We raise the lower bound on the order of every other component from 270 to 600.

## Two counting theorems

Let P count Petersen copies in G and c count components of F. For an unoriented edge e of G let t(e) count the components using it and P(e) the copies containing it. Each component counts once.

```
600 c ≤ 2,662,660,000 + 590 P
120 t(e) ≤ 834,176 + 136 P(e)
```

Positivity follows from c at least 4,437,767 or from a single edge used by at least 6,952 components. The positive parts of the local inequalities also give an additive lower bound.

We realize the two orbit systems as partitions of the same grid edges. Then we return different components to a common pentagon, whose 55 labels cannot all be in even parts. Neither threshold is proved inevitable.

# 02   States and supports

Distinct nonadjacent vertices have a unique common neighbour μ. There are no triangles or quadrangles. Add to a hexagon the common neighbours of its three opposite pairs. This gives an induced nine-vertex graph Q. Call its new points tips and its original vertices the core.

A flip removes one tip and inserts the common neighbour of the other two. This gives another Q and is reversible. If the leaving and entering points are adjacent, the ten vertices form Petersen. All three moves then insert the same point. Indexed by the omitted vertex, the ten states exhaust a Petersen component.

Call the other components open. Sections 2–4 and 10–13 of Study 872 give these facts and the following inputs. The order of a component is divisible by ten. Its support U is the union of the host vertices and edges of its states. For an open component the minimum degree of U is at least four.

If x has degree four in U, every three of its four neighbours occur together at x in a state, and each used three-branch orbit there has length four. Unless qualified, degrees below are in U.

# 03   Coordinates at one edge

Fix xy in G. The 56 neighbours of x other than y are rows. The 56 neighbours of y other than x are columns. Put p(i,a) at the common neighbour of row i and column a. Girth makes the cells distinct. They fill the 3,136 points outside the two closed neighbourhoods.

Between two rows there is a perfect matching. The common neighbour of p(i,a) and another row j is a cell of row j in a column b different from a. The reverse lookup is inverse. The same holds for columns. In all there are 86,240 edges between cells.

Take a grid edge from p(i,a) to p(j,b). Use x,y, both rows, both columns, these cells and either p(i,b) or p(j,a). The two choices give states Q differing by one flip. In the diagram the dashed circles mark the alternative third cells. The solid diagonal is the common grid edge.

# 04   Edge balance before taking cardinalities

Any extra edge within either choice in Section 3 gives a triangle or quadrangle. Conversely when x and y are both core, reading the other four hexagon positions recovers a unique grid edge and third cell. Thus the common component of the two states defines a colour of the grid edge.

If one end of xy is a tip, flipping a different tip keeps xy and puts both ends in the core. The colours present therefore correspond precisely to the components using xy. Fix one colour and let w(xy) count its grid edges.

Between rows i,j the matching permutes the columns from a to b. This is transport around y,i,j at centre x. Five consecutive children and the claw form a state. Sliding by one is a flip, so all edges of an orbit have the same colour. For example column a, p(i,a), p(j,b), column b and p(i,b) form such a window. The column description is symmetric.

Both endpoints partition the very same grid edges into orbits. Thus w is the sum of orbit lengths at either end and half the number of states of this colour with both x and y in the core. Each state has six core edges. For component order N this gives

```
Σ_{e ∈ U} w(e) = 3N.
```

# 05   A pentagon through each cell

Cell p(i,a) corresponds to the pentagon H = x,i,p(i,a),a,y. These 56² pentagons are exactly those through xy. In the grid graph of a colour let d(i,a) be the cell degree, zero if unused.

Each vertex of a pentagon has 55 neighbours off the pentagon. Groups consecutive in star order are perfectly matched. Starting at x the next two groups are those of p(i,a) and y. Choosing an outside neighbour j of x gives the unique successor p(j,b) and then column b.

One state of this grid edge consists of H with four consecutive outside points starting with those three. The fourth is p(i,b). Sliding along the transport keeps the colour. Consequently d(i,a) sums its pentagon orbit lengths, independently of which pentagon edge supplies coordinates.

Fixed points correspond exactly to Petersen copies containing H. A positive d of an open colour is at least two. The degrees of all colours at the same cell sum to 55. Section 19 uses this across components.

# 06   The reverse must exist in the support

Fix an open component. Keep the rows and columns it uses. Record a directed arc a to b for a coloured match from i to j. These arcs form disjoint directed cycles of length at least three. A two-cycle would give both diagonals and close the flip of the third cell.

For two successive arcs a to b to c on a row pair, the following five children are consecutive. Flip the claw tip y to insert the common neighbour t of the first and last points. The new tips are x, column b and t. Flip column b to insert k = μ(x,t).

```
p(i,a) — p(j,b) — b — p(i,b) — p(j,c)
```

Here k is a different row from i,j and differs from y, since otherwise the first move closes. Any realization must therefore have t adjacent to p(i,a), p(j,c) and k simultaneously.

The row k must lie in U but need not be among the active rows of this colour at xy. We may restrict k to the table when its rows exhaust the degree budget at x. This distinction matters in excluding small tables.

# 07   Balance in both directions

Let m,n count active rows and columns. On the m rows form R by joining rows with a grid edge of this colour between them. Define S on columns in the same way. Each link represents one or more permutation orbits with weight their total length.

Fix row i. An arc a to b from i to j places i on an orbit between columns a,b with a successor and a predecessor. From i to some k we must therefore see b to a. This k is unique and differs from j.

Across the outgoing tables at i, no arc is repeated and the union is symmetric under reversal. Both R and S have minimum degree at least two. At a degree-two vertex of R the two outgoing maps are inverses, so the transition stays constant along the path through it.

In particular if R is a cycle, every forward step uses the same permutation. Its orbits cover the active columns. For n at most five there is only one orbit.

```
m,n ≥ 3      w ≥ 3 max(m,n)
R = Cₘ   ⇒   w = m n
```

# 08   Normal forms on at most four by five

Suppose m is at most four and n at most five. If R is not cyclic it has four vertices and a degree-three vertex, called 0. Write a,b,c for its tables to rows 1,2,3, ordered by nondecreasing length. Each is a single directed cycle.

Their union is symmetric and has even size. The length of a is three or four. The number of undirected edges shared by a,b is half the sum of their lengths minus half the length of c, hence positive. Write a in consecutive digits from 0, choosing b to include the arc 1 to 0.

Complete b with one to three distinct digits from 2,3,4. Cancel reverse pairs in a,b. Reversing the remaining arcs gives c. Six labelled possibilities survive. Exchanging spare labels 3,4 or rotating the four-cycle leaves the three lines below. Each string closes cyclically.

```
Type      a       b       c
334       012     103     0213
345       012     1034    02143
444       0123    1042    0324
```

We may pad the alphabet to five symbols and leave some unused.

# 09   One more map determines the rest

Let d,e,f be the maps on rows 1 to 2, 1 to 3, 2 to 3. Write a star for reversal. Let M(A,B) reverse the union after cancelling opposite arcs. Balance at rows 1 and 2 requires

```
e = M(a*,d)       f = M(b*,d*).
```

The choice of d is empty or a simple directed cycle on five labels, giving 1 + 20 + 30 + 24 possibilities. Both e and f must belong to the same pool. Test arc collisions, triangles and quadrangles in the grid graph.

Compose arc relations in written order. An intersection of ad and b gives a triangle. Also test ae against c, bf against c and df against e. For quadrangles test the three pairs of two-step paths below for equal endpoints.

```
(ad, cf*)         (ae, bf)         (bd*, ce*)
```

Lean filters 75 candidates per normal form. None survive for 345 or 444. Only d = 0123 survives for 334, giving e = 032 and f = 123, of total weight 20. This step uses no support degree cap.

# 10   A geometric obstruction in the last table

If x has degree five in U, its neighbours are exhausted by y and the four rows. Use the steps 2 to 0 to 1 in a. By Section 6 the cells p(0,2) and p(1,1) must share a neighbour with another row. Only 2 and 3 remain.

For row 3 the map c already matches p(0,2) to p(3,1). This shares a column with p(1,1), so they cannot be adjacent. For row 2 the map d matches p(1,1) to p(2,2), in the same column as p(0,2).

This eliminates both choices. Each dashed segment in the diagram is an adjacency forbidden by a shared column. The obstruction holds even if the fifth column is unused.

# 11   Checking cyclic row graphs

For a cyclic row graph number along both cycles. Grid edges go from (i,j) to (i+1,j+1), modulo m,n respectively. Equal periods at most four immediately give triangles or quadrangles. In the remaining cases test the fourth branch.

For m equal to four with x of degree five, consider p = (0,0), q = (1,2). Only rows 3 and 2 are available. The point p already meets u in row 3, while q meets v in row 2.

```
u = (3,n−1)        v = (2,3 mod n)
```

If n is three then u shares a column with q and v with p. If n is five then u and v are adjacent. Either forced choice of common neighbour would give a triangle. This excludes both four-row cases.

For three rows and four columns transpose to the four-by-three case. In particular it is impossible when y has degree at most five. Unlike the test in Section 9 these exclusions explicitly use the degree at the relevant endpoint.

# 12   Consequences for small degrees and weights

By Sections 8–11 no edge in an open support has both degrees at most five. If the degrees are five and six, take x of degree five. Only the cyclic three-by-five table can survive. Section 16 treats this case further.

Now drop the degree restrictions. Since w ≥ 3 max(m,n), weights below 18 have both dimensions at most five. If both equal five, the row graph has at most five edges and minimum degree two. It is a pentagon, giving w = 25, a contradiction.

Orient the smaller side as rows. In the noncyclic case there are at most four rows and Section 9 gives only a candidate of weight 20. For cyclic tables use w = mn and girth directly. This leaves

```
w = 12     C₃ × C₄
w = 15     C₃ × C₅
w ≥ 18
```

The product notation indicates just the two cyclic orders, advanced simultaneously as in Section 11. These first two shapes are necessary local forms. We do not assert their realizability in a full Moore graph.

# 13   A 21-vertex structure from order four

There are two starting cases. If U has a degree-four vertex x, take any four-element orbit there by Section 13 of Study 872. Alternatively take an edge of weight 12 and let x be its three-row end. Put A = y and call the rows B,C,D. Both cases yield the same 21 vertices.

Take x, four neighbours and four children at each. Use labels modulo four from the A group. Matches from A preserve labels, while B to C, C to D and D to B add one. The matchings are saturated, so there are no extra edges among these 21 vertices.

In the second case we initially know the four-element tracks on ABC, ACD and ADB. For consecutive matches from B to C the reverse child comes from D because adding two equals subtracting two modulo four.

```
Bᵢ — Cᵢ₊₁ — Aᵢ₊₁ — Bᵢ₊₁ — Cᵢ₊₂
Bᵢ — Dᵢ₋₁ — Cᵢ₊₂
```

Thus the BCD track belongs to this component too. Rebase at any branch. The other three transfers still form a cyclic pattern or its reverse. This follows by relabelling via the new base matches, since the BCD lap has shift three, equal to minus one.

# 14   Forcing 24 distinct common neighbours

Exactly 24 unordered pairs in these 21 vertices are farther apart than two. Each line lists the points not reached in two steps from its left entry. Rotate B,C,D for the other lines. The three right entries are pairwise within distance two, so each outside point has at most two contacts inside.

```
A(i)     B(i+2)    C(i+2)    D(i+2)
B(i)     A(i+2)    C(i+3)    D(i+1)
```

Fix A. The adjacent columns Aᵢ and Aᵢ₊₁ give a rotation on three row labels in reverse coordinates. The two endpoints of Section 6 can be Bᵢ and Dᵢ₊₁ or either cyclic relabelling. All twelve far pairs avoiding the A group therefore acquire their common neighbours in this component.

Each branch can be the base. Every far pair occurs twice, once for each of the two parents it avoids. The two-contact cap separates all 24 common neighbours. Write Z for their set. Each original child gains three neighbours and has degree at least seven.

# 15   The second flip and the degree sum

For a far pair avoiding A let t be its new common neighbour. The second move of Section 6 at centre A inserts z = μ(A,t). It is outside the 21 vertices since neither of the two old contacts of t meets A. It is outside Z as well since vertices of Z meet only children in the old structure.

One z cannot serve two far pairs sharing a child, by a quadrangle. There are twelve pairs on twelve children, so one z handles at most six. Each parent gains at least two neighbours, distinct across parents. The four parents also reach degree seven.

The support size s is at least 21 + 24 + 8 = 53. If l members of Z have degree four, each meets two distinct z of degree at least seven. A z of degree d at least seven meets at most d−1 such points, and d−1 ≤ 2(d−4). The total excess above four at these z is at least l.

Let E count edges in U. Use one extra degree at each of the other 24−l points of Z, then w ≥ 12 and divisibility by ten.

```
2E ≥ 4s + 20 × 3 + (24−l) + l ≥ 296
N ≥ 4E ≥ 592       ⇒       N ≥ 600.
```

# 16   Three by five forces 40 vertices at degrees five and six

Suppose neither starting condition of Section 13 occurs. The minimum degree is at least five and all weights are at least 15. For an edge of degrees five and six, Section 12 gives a three-by-five table with x on the three-row side and y on the five-column side.

Transpose and work at y. Index rows modulo five and columns modulo three. Start with the two endpoints, five rows, three columns and fifteen cells, or 25 vertices. The two points requiring a meeting after consecutive arcs are

```
p = (i,j)               q = (i+1,j+2).
```

The previous neighbour (i−1,j+2) of p shares a column with q, and the next neighbour (i+2,j) of q shares a column with p. Two rows are excluded. All six edges at y are accounted for, so the replacement row must be i+3.

The meeting point cannot be an old cell because the two other columns already match p at the adjacent rows. Nor can it be an old parent or base endpoint. Different i give distinct replacement rows with only y as common neighbour. At fixed i two different j cannot use the same point since it and row i would then have two common neighbours.

```
s ≥ 25 + 15 = 40.
```

# 17   Charging the neighbours of weight 15

For any edge of weight 15 take x at its three-row end, A at the other end and B,C,D the rows. Use Section 13 coordinates modulo five. Each of ABC, ABD, ACD has a used orbit of length five.

Consider xB. We already have ten units from ABC and ABD. Look at the five reverse transitions on BC in Section 13. Now D cannot supply the reverse, because Bᵢ via Dᵢ₋₁ reaches Cᵢ₋₂ instead of Cᵢ₊₂. A cannot repeat either.

The five reverse steps have different initial matching edges. Even with varying replacements they require at least five more units on faces with BC and an outside branch. BD costs another five on different faces. Thus xB, xC and xD each have weight at least 20.

Each 15-edge marks its original ten units at each of the three neighbours, only at its three-row end. At a given end of a receiving edge no orbit unit is marked by two sources. The third edge of any such face also weighs at least 20 and cannot be a second source.

# 18   Summing over the component

Let L count edges of weight 15, H edges of weight at least 20 and M the weight sum of the latter. Counting at both ends of a heavy edge gives 30L ≤ 2M by Section 17. The remaining R edges weigh at least 18. With W the total weight, use M ≥ 20H and M ≥ 15L to get

```
7M ≥ 120H + 15L
7W ≥ 7(15L + M + 18R) ≥ 120E.
```

We show E is at least 105. Write a for the number of degree-five vertices. They are independent, so 5a ≤ E. For s at least 40 combine this with 2E ≥ 6s−a.

If s is below 40, Section 16 makes every neighbour of a degree-five point have degree at least seven. Expanding two levels from a degree-five point yields s at least 36, or at least 37 if there is none. Let D be total degree excess above six on degrees at least seven.

```
D = 2E − 6s + a,       5a ≤ 7D
14E ≥ 42s − 2a,       a ≤ E/5,       E ≥ 105.
```

The capacity inequality uses d ≤ 7(d−6). Apply W = 3N and combine with Section 15. Every open component satisfies

```
N ≥ 600.
```

# 19   Sharing the labels of one pentagon

Return to one base edge e = xy and allow all colours. For any open colour let o count the cells of odd positive degree. By Section 5 it counts the pentagons on which this component uses an odd number of labels.

At each cell H the open degrees plus the number of Petersen copies through H sum to 55. Thus some open degree is odd or a copy contains H, possibly both.

Each Petersen copy through e supplies four pentagons at this edge and two diagonal grid edges on its two rows and two columns. Put p = P(e). Counting cells and grid edges respectively gives

```
Σ_open o + 4p ≥ 3,136
Σ_open w + 2p = 86,240.
```

Using only the floor of 12 on w would discard the first line. We incorporate the cost of odd degrees into the inequality for each component before summing.

# 20   The cost of odd degrees in a row

Orient with m ≥ n. In an active row i take its k positive cells. Each degree d is at least two and below k. Each edge from the cell uses a different target column, and the reverse arc makes that column active in this row too.

Let δ be the sum over the row of d minus two when d is odd, with no deduction otherwise. Every cell contributes at least one. The row degree sum is even by reversal, so δ is even.

```
δ = Σ d − 2 × #odd        δ ≥ 4.
```

For k equal to three all degrees are two. For k at least five the cost reaches six. Thus equality at four requires four positive degrees all equal to three. All twelve directed arcs on the four column labels are then used.

Each neighbouring row supplies a three- or four-cycle. Twelve splits into four threes or three fours. Yet the only directed four-cycle disjoint in arcs from a given one on four symbols is its reverse. Three cannot coexist. The row therefore has exactly four neighbours, contributing three each.

# 21   Per-colour inequality and global bounds

Row costs sum to 2w−2o. If m is at least six this is at least 24. At four rows each cost is at least six. With at most three rows all degrees are at most two and w is at least 12. Thus w−o ≥ 12 in these cases.

For m equal to five the same holds with at most three rows of cost four. Otherwise at least four rows contribute a triangle to each other row. All ten pairs are covered and w = 30. Each odd cell has degree at least three, so o is at most 20. In all cases

```
10w ≥ 120 + 9o.
```

Sum over open colours and substitute Section 19. Of the t(e) colours using e, exactly p are closed. Take positive parts edge by edge and use the fifteen edges of each copy.

```
120 t(e) ≤ 834,176 + 136 P(e)
Σ_e max(0, 120 t(e) − 834,176) ≤ 2,040 P.
```

Independently Section 18 gives T ≥ 10P + 600(c−P), where T counts the 2,662,660,000 hexagons. Both bounds hold simultaneously without a probabilistic independence assumption.

# 22   Enumeration without normal forms

For each row pair examples.py lists the empty map and every directed cycle of length three through five on the available columns. Add edges by rows. Backtrack on matching conflicts, triangles and quadrangles. At the end of a row test reversal symmetry. Require all rows and columns to occur.

The last column adds the necessary test of Section 6 under row exhaustion. Counts are labelled, without quotienting by symmetries. Passing means only that this test has not excluded the table.

```
m   n     balanced + girth     row test
3   3             0                0
3   4             6                6
4   3             6                0
4   4            72                0
3   5            24               24
4   5            72                0
```

Starting from a single state of the 21-vertex model, use only existing common neighbours. This reaches 72 states with exactly 24 missing meetings. The 25-vertex model yields 60 states and all 15 targets in the orientation of Section 16.

A control on all 175 edges of the degree-seven Moore graph gives 45 copies per edge. Each occurs on fifteen edges, leaving 525 distinct copies.

# 23   Scope of the Lean checks

P873.lean uses Lean 4.19.0 and Std. All 43 theorems have axiom reports. Only propositional extensionality, classical choice and quotient soundness are allowed. The finite checks use kernel reduction.

## Checked statements

Small checks the normalized arc lists, filters the three forms and verifies uniqueness. From incidences, uniqueness and the replacement conditions, Plane excludes the final table, proves the column and triangle obstructions and separates the fifteen new points.

Incidence checks the equality of sums for two partitions of the same edges and the capacity after regrouping positive degrees by pentagon. Ledger derives the per-colour bound from row conditions. Separate theorems check the numerical cases for 600 and both global counting consequences.

## Arguments supplied by the text

Constructing the components and orbits, reducing real tables to normal forms, propagation from the 21 vertices, nonduplication of charges and supplying the numerical hypotheses remain arguments on paper. Neither main result is yet assembled in Lean from the Moore graph axioms alone.

# 24   What remains for unconditional positivity

If P vanishes we have two simultaneous restrictions. All 2,662,660,000 states form at most 4,437,766 components. Each edge occurs in at most 6,951 components. Every pentagon must also have odd label multiplicity in at least one component.

Why are these numerical conditions insufficient? At the level of totals one could put all states into one large component, count it once at each edge and give it all 55 labels on every pentagon. Both upper bounds and parity hold. This numerical allocation does not construct a Moore graph.

A next test is to fix the five edges of a pentagon. Their five odd-degree records must come from the same transport orbits. Simply adding them would repeat the count. Can paths of the same colour in adjacent tables force a flip cycle shorter than nine or restrict very large open components?

## Sources and notation

Study 406 supplies pentagon transport. Study 872 develops hexagon flips, orbit windows and the short-cycle criterion. W here denotes only the component weight of Section 18. Earlier repetition statistics are separate. This working paper has not been peer reviewed.
