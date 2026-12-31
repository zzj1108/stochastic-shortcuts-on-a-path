# Three switches and three consecutive bases

*Study 875   ·   When pentagon orbits meet in a flip component*

Zijia Zhang  ·  2027-01-01  ·  Working paper, not peer reviewed

Research, writing and formalization assisted by ChatGPT.

Let G be a hypothetical Moore graph of degree 57 and diameter two. Start with a three-cycle on a pentagon H. Can we follow one edge of H to a transposition on another pentagon? A connection of this kind puts both orbits in the same hexagon flip component of Study 872.

## Local theorem

Write w for the weight of this component at a host edge. If three consecutive edges of H all weigh at most 32, one of them allows a visit to a transposition within three switches. For a single edge, weight strictly below 30 suffices. We construct the isolated table at equality and show how neighbouring tables restrict its use.

## Global consequence

Write P for the Petersen count and I for the total number of incidences of components with host edges. In the notation of Study 874 we obtain

```
1,200 I ≤ 638,050,795,200 + 18,396 P.
```

If P is zero, I at least 527,642,389 forces local mixing. We do not prove that I reaches this value or that P is positive.

# 02   The precise extremal case

The host has 3,250 vertices, 92,625 edges, no triangles or quadrangles and a unique common neighbour μ for distinct nonadjacent points. Each vertex of a pentagon H has 55 neighbours off H. In star order consecutive groups of such neighbours are perfectly matched by host edges.

One lap gives a permutation. Changing the start conjugates it and reversing direction takes its inverse. Call the outside neighbours labels. Fixed points correspond to Petersen copies through H. Without a copy the odd number 55 puts at least three labels in orbits longer than two.

Call H extremal if this minimum holds and it has no fixed points. Its entire cycle type is

```
3¹ 2²⁶       55 = 3 + 26 × 2.
```

Having exactly one three-cycle does not preclude longer cycles. Sections 6–14 allow them in the local theorem. Section 22 counts hits only on pentagons of the precise extremal type, treating other types separately in the same inequality.

# 03   Colouring orbits by components

Add to a hexagon the common neighbours of its three opposite pairs. This gives a nine-point state Q with three new tips. Removing one tip and inserting the common neighbour of the other two is a flip. Write F for the graph of these states and flips.

Study 872 gives one ten-state component per Petersen copy. All other components are open. H together with four consecutive labels in star order gives a state. Sliding by one is a flip. Each orbit therefore has a unique component, its colour K.

Mixing means that distinct orbits belong to the same K, possibly on different pentagons. Sliding within an orbit is allowed before each switch. A bound of three switches counts changes of pentagon. It allows multiple flips in F along the way.

The support of K is the union of the vertices and edges of its states. For a host edge e let t(e) count components using it, once per component.

```
I = Σ_e t(e)       h = # pentagons = 58,094,400
```

# 04   Two shifts on one table

Fix the base xy. The other neighbours of x are rows and those of y are columns. The cell p(i,a) = μ(i,a) corresponds to the pentagon x,i,p(i,a),a,y. Write a directed grid edge as

```
d = (i,j,a,b)       p(i,a) → p(j,b).
```

By Sections 3–5 of Study 873 the grid edge with the base, both rows and columns and either point of the other diagonal gives two states related by a flip. The undirected grid edge has a well-defined colour. The number of edges of colour K is w.

For fixed rows the matching induces a column permutation. Let R advance along it. The transpose for fixed columns is S. Write L for reversal, called I in the code. All three operations preserve colour.

```
R d = (i,j,b,c)       S d = (j,k,a,b)
L d = (j,i,b,a)       L R L = R⁻¹       L S L = S⁻¹
```

Darts starting at one cell correspond bijectively to labels at x on the associated pentagon. The label is the second row j.

# 05   Reading a lap and switching pentagons

Compose from right to left. Reverse and then apply S to get J. If the second row of Jd is r, the two transformations are

```
J d = S L d = (i,r,b,a)       T d = R J d = (i,r,a,c).
```

T is exactly the pentagon lap from x. In each column below a vertex of the star order sits above its outside label.

```
x      p(i,a)      y      i         a         x
j      p(j,b)      b      p(i,b)    p(r,a)    r
```

J changes the pentagon cell from (i,a) to (i,b) and turns the transition j to r into r to j. Since J is an involution and TJ = R, the reverse transition lies in the same component. The transpose RL changes the cell to (j,a).

```
T² = R S R⁻¹ S⁻¹
```

Thus the two inverse shifts in opposite orders agree exactly on fixed points and transpositions. In an open component this detects precisely the transpositions.

# 06   Expansion in three switches

Fix one base. Take as vertices the pentagon orbits of one colour on this table. From any dart of an orbit apply SL or RL to enter another orbit. These are the two switches used throughout.

An orbit of length at least three supplies at least three darts at its cell. Their target rows are distinct and so are their target columns by the two matching rules. One switch thus reaches three other columns in the row and three other rows in the column.

Assume no transposition on a different pentagon is reached in three switches or fewer. At the starting cell we can always use the original three-cycle, even if a path returns there. Let X,Y be the rows and columns seen within two switches, including the start. Both sets have size at least four.

Each such row has a long orbit reached within two steps. One more step gives, including that cell, at least four distinct cells of this row carrying long orbits. Thus the row contributes at least twelve darts. The same holds for columns.

```
12 × max(size X, size Y) ≤ 2w
```

# 07   Why four rows and four columns fail

Suppose X,Y both have size four. In the initial row i take the start and the other three cells reached by one horizontal switch. At each choose the orbit so reached. Every target row and column remains in X,Y since another step stays within two switches.

Each orbit uses at least three labels. The target row cannot be i and the column cannot stay fixed. Thus each uses exactly the other three rows and the other three columns. Fixing a target row j gives a permutation of the four columns by injectivity of the row matching.

This permutation has neither fixed points nor transpositions. A transposition would supply both diagonals of a rectangle and close the flip. We would have three arc-disjoint four-cycles. Fix the first as (0123). Only its reverse is disjoint from it, leaving no third choice.

At least one projection has five positions within two steps. Section 6 now gives the single-base criterion.

```
no visit within three switches  ⇒  w ≥ 30
```

# 08   Equality at thirty

Keep the no-visit assumption and put w = 30. Choose the side with five positions as rows. These rows exhaust the sixty darts. Each row has four positive cells with exactly three labels forming a single three-cycle at each. No other orbits remain on this table.

Every column has an even dart count by reversal of the outgoing arcs. The three target rows at a cell are active in the same column by reversal. Thus an active column uses at least four rows and an even number of positive cells, hence exactly four. There are five columns. The holes outside the twenty active cells form a perfect matching. Number rows and columns from 0 to 4 with holes on the diagonal.

In one row the four cells supply all twelve directed arcs between their four column names. Each other row shares only three active columns with it. Every row pair therefore gives one three-cycle.

# 09   A table specified by parity

For distinct i,j,a,b,c record whether the dart (i,j,a,b) occurs. Cycling a,b,c preserves the answer and swapping a,b changes it. Swapping i,j also changes it since the reverse matching is inverse.

For fixed i,a,b the two candidate target rows are j and c. Exactly one occurs, so swapping j,c changes the answer. These transpositions generate the symmetric group. After relabelling if necessary the rule is

```
(i,a) adjacent to (j,b)    ⇔    (i,j,a,b,c) even.
```

Take the two endpoints, five rows, five columns, twenty cells and the prescribed edges. This gives a partial graph on 32 vertices. Pairwise checks exclude triangles and quadrangles. The three darts of each cell form a three-cycle under T, so even arbitrarily many switches find no transposition on this table.

This is a boundary example for the single-table test. It supplies neither complete tables at other bases nor a Moore graph.

# 10   Row restrictions from a neighbouring base

In the central table xy of Section 9 consider the neighbouring base xi. If xi also meets the equality conditions in Section 8, it uses only five rows at x. Every central row pair i,j already supplies a claw orbit of this colour on branches y,i,j. Thus y and the four other j exhaust the five rows.

Take an odd tuple (i,j,a,b,c). The even rule gives two successive steps a to c to b in the column map from i to j. The two flips of Section 6 of Study 873 supply

```
p = (i,a)      q = (j,b)      t = μ(p,q)      z = μ(x,t).
```

After the second flip the claw at x has branches i,j,z with z distinct from i,j,y. It must be a row at xi and therefore one of a,b,c. This restricts active rows in another table. The host vertex x still has 57 neighbours.

The central table alone allows an outside row for z and would not justify the binary choice below.

# 11   Exactly one of two candidate edges

For an unordered pair u,v let Z(uv) mean that cells (u,v) and (v,u) are adjacent in the host. Their edge may have another colour. Z asks only about adjacency in G.

For the odd tuple in Section 10, p already meets (c,b), which shares a column with q. This excludes row c. In row a, q matches (a,i). In row b, p matches (b,j). All three matches follow from Section 9.

Thus row a realizes t by Z(ia) and row b by Z(jb). Both together would give p and q two distinct common neighbours.

```
Z(ia) + Z(jb) = 1
```

In the PDF solid edges are prescribed matches and dashed edges are the alternatives.

# 12   Five tests rule out three consecutive equalities

Suppose three consecutive edges xi, xy, ya on H all have weight 30 and no visit within three switches. H gives cell (i,a) at xy, so i differs from a. Use an even relabelling to make i zero and a one.

The base xi imposes the tests with first row zero. Transposing the central table exchanges two pairs of positions, preserving parity and Z. Hence ya imposes all tests with first row one. Only these five odd tuples are needed.

```
(0,2,1,3,4)     (0,3,4,2,1)     (0,2,4,1,3)
(1,3,2,4,0)     (0,3,1,4,2)
```

They force alternation of five binary variables around a cycle, impossible on returning to the start.

```
Z(01) — Z(23) — Z(04) — Z(12) — Z(34) — Z(01)
```

By Section 7, if three consecutive weights are at most 30 then one base allows a visit in at most three switches. Without any hit on H, at least two weights reach 31.

# 13   A miss cannot have weight 31

Use as rows the side of Section 7 with at least five positions seen. Assume w at most 32. Five rows each have at least twelve darts. Another active row would need at least six more. There are exactly five rows and their totals are even. Call a row tight when it has twelve darts.

A tight row has four long-orbit cells of three darts each and nothing else. By Section 7 three four-cycles cannot supply its twelve arcs. There are at most four other rows and each map has length at least three. All four must contribute one triangle each.

Four tight rows fix all ten row pairs at length three, giving w = 30. This excludes 31. At 32 exactly three rows are tight and the other two have fourteen darts each. Nine row pairs have length three and the final pair has length five.

```
32 = 9 × 3 + 5
```

Each loose row needs at least five columns and already has four cells of degree at least three. It uses precisely five columns of degrees 3,3,3,3,2. The common five-cycle identifies their column sets.

# 14   A five-cycle cannot contain a triangle

The four triangles at a tight row use different triples. A repeated triple would give an inverse pair and leave another inverse pair. Any two triangles on four symbols share an edge, repeating a dart. Thus the two triangles to the loose rows cover the four columns of the tight row. Only five columns occur in the table.

There are twenty degree-three cells. Each column contains an even number, at most four, hence exactly four. The three tight rows miss different columns, named 0,1,2. Each pair of tight rows uses all three common columns. Each triangle from a tight row to a specified loose row thus uses the two unmissed numbers and one other column.

At that loose row each of 01,12,20 occurs in one direction. To supply the reverse arcs the remaining five-cycle must contain all three undirected edges, impossible.

```
no visit  ⇒  w = 30  or  w ≥ 33
```

This raises the three consecutive bounds of Section 12 to 32. If all five bases miss, at least two weights reach 33.

# 15   Light edges needed for the count

Fix a base and an open colour K. Let m,n count active rows and columns with m ≤ n after transposition. Join row pairs carrying grid edges of this colour to obtain the row link. Define the column link likewise. Each link carries whole cycles of the opposite coordinates, each of length at least three.

Column arcs leaving one row are distinct and closed under reversal. Their count is even. The row link has minimum degree two and forward maps propagate unchanged through degree-two vertices. This holds after transposition as well. Thus w is at least 3n.

Sections 6–13 of Study 874 give the following table. End periods are claw periods read on the same pentagon. Adjacent light edges agree on the shared period.

```
w        shape      short    long     next at long end
12       3 × 4        3        4       12 or ≥24
15       3 × 5        3        5       ≥25
18       3 × 6        3        6       ≥24
```

Only transpositions occur on light edges. Adjacent twelves can share only a long end. Call all other edges heavy.

# 16   Weights twenty and twenty-one

First take w equal to 20 or 21. If one link is entirely of degree two, all positive cells have two labels. For n equal to six or seven the larger link has at most seven edges. Six vertices and seven links require seven maps of length three.

Even degrees give 4,2,2,2,2,2. The graph consists of a triangle and a quadrangle sharing one vertex. Propagating the length-three map through the two degree-two vertices of the triangle gives a grid triangle. Thus for n at least six the larger link must be all degree two.

For weight 20, six degree-two vertices give a hexagon or two triangles, of total weight divisible by three. Seven vertices cost too much. Weight 20 therefore requires n at most five.

For m ≤ 4 and n ≤ 5 the noncyclic classification of Study 873, Sections 8–9, leaves just the complete four-row link on a four-by-four table of weight 20. Eight cells have degree three and eight degree two. In the cyclic case w = mn, leaving only four by five at 20 for these two weights.

# 17   The remaining five-by-five case

Let m = n = 5 with w ≤ 21. Five links form a pentagon costing 25. With six links a degree-four vertex gives two triangles with a shared vertex. The three weights of each triangle agree and are at least four, exceeding the budget.

Otherwise two degree-three vertices are joined by three internally disjoint paths with degree-two interiors. At either end the three lengths have equal total at both ends, even and at least ten. For nonadjacent ends it is at most ten. For adjacent ends twice that total is at most 21 + 5 − 3, since one link misses both ends. Hence it is ten.

Lengths 3,3,4 require the two triangles to cancel one reverse pair of arcs and use four symbols. The remaining arcs reverse to the four-cycle. Propagation along the paths cannot cover five columns.

Seven links must all have length three, with degrees 4,4,2,2,2. At a hub four triangles without inverse partners share exactly one edge per pair and together use only four symbols. Indeed, given 012 and 013, each other triple must contain 02 or 12 and also 03 or 13 without using 01. With an inverse pair the other two are also inverse. The direct map between hubs then reverses one of the two-step paths, giving a grid triangle.

# 18   Degree-two cells at weights 22 and 23

Write p for the number of degree-two cells. We need at least 13 at weight 22 and at least 7 at weight 23. Only n at least five matters. The larger link has at most seven edges. Each degree-two vertex contributes at least three such cells. Maximum degree is at most four by simplicity or the degree sum.

A degree-three vertex has ten or twelve arcs. With seven links the other four cost at least twelve. With six links use the three-path argument of Section 17 with 23 in place of 21. Twelve arcs on four symbols would need three disjoint four-cycles. Otherwise the cell degrees two or three give at least two twos.

At 23 the degree sum already gives at least seven. At 22 an all-degree-two link suffices. Otherwise there are two degree-three vertices. With six links two triangles would cost a multiple of three. With seven the unique length-four link joins the odd vertices.

Only degrees 4,3,3,2,2 lack three cells. Deleting the hub leaves a four-vertex path with the four-cycle in the middle. Both end maps propagate from the hub and arc balance fixes the middle map. The hub must use five symbols or the smaller side has at most four positions, excluded by the classification cited in Section 16. Its twelve arcs on five cells give at least three twos.

# 19   Allocating points by cell degree

Score each label of an open colour on one base. Let d be the degree of this colour at the cell, possibly including several orbits. Scores correspond to the indicated weights.

```
w                         d = 2        d ≥ 3
12, 15, 18             100,80,70          —
20  cyclic                  60            —
20  complete link           75           50
21                          58            —
22, 23                      58           50
24                          50           50
25 through 29               48           48
30                          40           40
31, 32                      39           39
33 or more                  37           37
```

Each open component-edge incidence earns at least 2,400. For constant scores multiply by 2w. The complete link gives 8 × 2 × 75 + 8 × 3 × 50. At 22 and 23 we have at least

```
50 × 2w + 16p ≥ 2,400.
```

The extra points on degree-two cells keep the score of every long-orbit label at most fifty on each edge.

# 20   A transposition label on five edges

One label earns at most 408 on the five edges. If an edge earns 75, both neighbours are heavy. The corresponding row in the complete link has three neighbours. The same three claw partners occur at the shared endpoint in the adjacent table. A light table would allow only two.

There are at most two lights. With two, only one edge can earn 75 and the other two heavies earn at most 60 each, giving at most 395. With at most one light the sum is at most 400. Now exclude the 75 case.

Light edges switch ends, so there is a heavy edge. With four lights at most two are twelves. A 15 requires a heavy score at most 48. If both other lights are eighteens the heavy score is at most 50. The largest upper bound is

```
100 + 100 + 80 + 80 + 48 = 408.
```

Three twelves split into a pair and a singleton. Both gaps are heavy. One joins a short and a long end and earns at most 50. The other joins two period-three ends, excluding the cyclic 20 with periods four and five. It earns at most 58. The remaining cases follow by addition.

```
100 + 100 + 100 + 50 + 58 = 408
```

# 21   A budget over all pentagons

On each pentagon H let f,b,l count fixed labels, labels in transpositions and labels in longer orbits. Write Q(H) for the score from open components alone. By Sections 19 and 20

```
f + b + l = 55       Q(H) ≤ 408b + 250l
Q(H) ≤ 21,966 + 66f.
```

If f vanishes, parity forces l at least three, so the first bound is largest at l equal to three. Otherwise use 408(55−f).

Each Petersen copy supplies twelve fixed records and fifteen support edges. Choose one label group per pentagon and read each label on all five bases via matching. Changing the start preserves orbit and colour, so the cell and pentagon sums agree.

```
2,400(I − 15P) ≤ Σ_H Q(H) ≤ 21,966h + 792P
1,200 I ≤ 638,050,795,200 + 18,396 P
```

If P is zero, I is at most 531,708,996. The mean per host edge is at most 5,740.448. No uniform cycle type is assumed.

# 22   How many pentagons must mix locally?

Count a hit only on an extremal pentagon of Section 2. Its three-cycle must reach a transposition on a different pentagon within three switches on a single base. Write M for the number of pentagons hit. Count each once regardless of how many bases work.

Without a hit, at least two weights reach 33 and all are at least 30 by Section 14. Each of the three labels earns at most 194. A fixed-point-free nonextremal pentagon has l at least five and scores even less.

```
52 × 408 + 3 × 194 = 21,798
Q(H) ≤ 21,798 + 234 f + 168 × 1{hit}
```

Sum including pentagons with fixed points. The three implications below specialize to zero P.

```
2,400 I ≤ 1,266,341,731,200 + 38,808 P + 168 M
I ≥ 527,642,389     ⇒     M ≥ 1
I ≥ 530,000,000     ⇒     M ≥ 33,680,172
M = 0               ⇒     I / 92,625 ≤ 5,696.544
```

M counts starting pentagons. Multiple hits may lead to the same component.

# 23   The cost of complete separation

Now assume every pentagon is extremal. Take a component K with a three-cycle but no transposition anywhere. K has either zero or three labels on each pentagon. Let h(K) count the pentagons on which it occurs.

No support edge can give a hit, so every w is at least 30. From each used cell both switches have three distinct targets. Every active row and column has at least four used cells of this colour.

A degree-four support point would leave only three rows at an incident base, impossible. Weight 12 is also excluded. Thus the branch without weight 15 in Section 21 of Study 874 applies, giving at least 114 support edges E.

For the order N of K use the identities in Sections 3–4 of Study 874.

```
3N = Σ_e w(e) ≥ 30E       15h(K) = 6N
N ≥ 1,140       h(K) ≥ 456.
```

A local miss rules out contact within a bounded distance. These size bounds require absence of transpositions throughout K.

# 24   Independent checks and boundary examples

The script examples.py builds the partial graphs directly. For every dart it computes a lap by five common-neighbour queries and compares with RSL. It checks both matching directions, girth, the inverse-shift test and shortest switch distances to transpositions in the orbit graph.

```
w       2-cycles      3-cycles      distance from triples
20          8             8                  1
22         16             4                  1
23         17             4                  1
30          0            20              unreachable
```

One example per displayed weight is shown. Five cyclic tables are also tested. The program checks the prescribed matches for all sixty odd tuples in Section 11, then all 1,024 assignments to the ten swap edges. Each specified row admits two assignments. Any two distinct rows admit none together.

The script check.py uses fourteen orientation or score types and tests 537,824 words, including some allowed only in the relaxation. The score cap is 408. This checks numerical consequences of the local rules.

# 25   Lean verification scope

P875.lean uses Std in Lean 4.19.0. The log lists foundational dependencies for sixty-three theorems. The audit matches declarations with reports and allows only propositional extensionality, choice and quotient soundness.

Table derives reverse transitions, the commutation test, four distinct columns at a three-cycle and colour propagation from supplied dart operations. Radius rules out three legal disjoint maps on four positions and derives the threshold of thirty from line counts and a closure condition.

Gap checks the tight-row count and the triangle obstruction in a five-cycle. Swap checks the competing meetings, the matches of five odd tuples and the binary contradiction. Sparse and Score verify small-table parameters and score inequalities. Ledger, Local and Cross prove the aggregate bounds on supplied records, counting individual bases or distinct pentagons.

The paper constructs tables from the host, derives line inputs from reachability, classifies equality, changes bases, handles small-table geometry and identifies the score sums. These conditions are explicit inputs to the code. End-to-end formalization from the Moore axioms remains open.

# 26   What remains to be excluded

For zero P, Study 874 allowed I up to 537,857,320. The new cap is 531,708,996. If no extremal pentagon is hit the cap drops further to 527,642,388. These bounds address different questions.

Local mixing puts two nonfixed orbits in one flip component. It gives no fixed label, so hits cannot be counted as Petersen copies. When I is small many orbits may still concentrate in few components.

A next test concerns the first additional row. At weight 33 with six active rows, five lines of Section 6 cost at least twelve darts each and the sixth at least six. This exhausts all darts, forcing five tight rows. Five active rows with several loose rows must also be considered.

## Inputs from the series

Study 872, Sections 2–4 and 10–13. Study 873, Sections 3–9 and 20. Study 874, Sections 3–15 and 21. The adjacent README.md lists replay materials and formal assumptions.
