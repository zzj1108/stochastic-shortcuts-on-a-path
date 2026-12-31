# Petersen copies at a shared receiving edge

*Study 877   ·   Compatibility of the two endpoint matchings*

Zijia Zhang  ·  2027-01-01  ·  Working paper, not peer reviewed

Research, writing and formalization assisted by ChatGPT.

Let G be a hypothetical Moore graph of degree 57 and diameter two. Each of the three ways to attain the five-edge score of 394 in Study 876 requires two edges of weights 15 or 18 meeting a common edge at their long ends. We compare the actual host matchings prescribed by the two tables.

## Local conclusions

One open table of weight 18 forces three Petersen copies. A fifteen and an eighteen cannot share the receiver this way. Two eighteens force at least six copies and receiver weight at least 38. Two fifteens require weight at least 36 and contact with long orbits on two other pentagons within two switches.

## Global consequence

Let P count Petersen copies and I count incidences of components with support edges. We obtain

```
2,400 I ≤ 1,152,709,084,800 + 35,064 P.
```

We do not prove that an eighteen occurs or that I must reach the threshold for positivity.

# 02   Flip components and labels

G has 3,250 vertices and 92,625 edges, no triangles or quadrangles and a unique common neighbour μ for distinct nonadjacent points. Add to a hexagon the common neighbours of its three opposite pairs to form a nine-point state. A flip replaces one added point by the common neighbour of the other two.

By Study 872 each Petersen copy gives one closed component of ten states. The others are open. The support is the union of the vertices and edges of its states. I counts each support edge once per component.

Each vertex of a pentagon H has 55 neighbours off H, called labels. Consecutive groups in star order are perfectly matched. A lap defines a permutation. H with four consecutive labels gives a state and sliding the window is a flip. Each orbit thus has a definite component K, its colour.

Transpositions and three-cycles refer to permutation orbits. Fixed labels correspond to Petersen copies through H. An open component can force copies belonging to other components near its support.

# 03   A table and its two matchings

Fix a base ab. Its rows are neighbours of a other than b and its columns neighbours of b other than a. Cell (i,j) is the common neighbour of row i and column j. It represents the pentagon a,i,(i,j),j,b. Each pair of rows or columns is perfectly matched.

By Study 873, Sections 3–7, a grid edge with its rows and columns, a,b and either point of the other diagonal gives a state. The choices differ by one flip, giving the grid edge a colour. The number of undirected grid edges of colour K is the weight w.

The cell degree d in K counts the labels of K on the pentagon, independently of the base. Positive degrees of open colours are at least two. Matches of one colour on a row pair consist of whole permutation cycles of length at least three. The same holds for columns.

Within one row record each outgoing match as an arc between columns. Arcs do not repeat and the predecessor on the column pair supplies the reverse. This gives a simple graph of cell degrees d. Its degree sum is the row total s.

```
Σ s = 2w       s even       s ≥ 6 on active lines.
```

# 04   Four branches at a light edge

Fix an open component K. Study 874, Sections 5–13 lists all positive weights below 20, called light. Other positive weights are heavy. In the table k is the claw period at the long end and the short period is three.

```
w       k      next edge at long end
12      4            12 or ≥24
15      5               ≥25
18      6               ≥24
```

Write aA for a light edge with long end a. Its table has three rows b,L,R and k columns Aⱼ indexed modulo k. Write bⱼ,Lⱼ,Rⱼ for the cells. Each Aⱼ meets the three cells at its index. The following are also host edges.

```
bⱼ — Lⱼ₊₁       Lⱼ — Rⱼ₊₁       Rⱼ — bⱼ₊₁
```

Each forward match advances the index by one. Each cell has exactly two labels in K. Adjacent light edges must agree on their shared claw period.

# 05   An eighteen forces three copies

Take k equal to six. Keep centre a and branches b,L,R, omitting A. Three forward steps add three to the index and six steps return. The three starts r equal to 0,1,2 give three hexagons.

```
bᵣ, Lᵣ₊₁, Rᵣ₊₂, bᵣ₊₃, Lᵣ₊₄, Rᵣ₊₅
```

Opposite hexagon vertices meet the same branch. The three branches and their centre complete the hexagon representation of Petersen. Every pair not specified as an edge on these ten vertices already has a common neighbour. An extra edge would make a triangle, so the copy is induced.

The three hexagons partition the eighteen children. The copies intersect pairwise in exactly the centre and three branches. These are three distinct vertex sets. The numbers in the PDF are child indices.

```
w = 18   ⇒   P ≥ 3
```

# 06   Counting repeated eighteens

Let W₁₈ count open component–edge incidences of weight 18. For each record the long end a, the short end A and each of the three copies of Section 5, one record per copy.

Conversely fix a copy and one of its vertices a. Its three neighbours specify the branches. At most 54 choices remain for A. Once A is given, any rim edge of the copy is a grid edge at aA. Its colour is unique, so K is determined as well.

The rim is precisely what remains after removing a and its three neighbours from the copy. It is determined by the record. No ordering factor for the three branches is needed. Thus

```
3 W₁₈ ≤ 10 × 54 P       W₁₈ ≤ 180 P.
```

In particular every open table in a Petersen-free candidate avoids weight 18. This leaves weight 15 possible.

# 07   Aligning both cycles on the receiver

Let H be a,A,x,B,b. Two light edges aA and bB meet the receiver ab at their long ends a,b. They belong to one open component with labels on H. Let their periods k,l each be five or six.

At ab use the children bⱼ of the first light table as columns j, starting at B. The corresponding children of the second table give rows i starting at A. The central cell (0,0) is x. Its two matches identify rows and columns with indices one and minus one. Choose orientations so the matches are (1,1) and (−1,−1).

The two axes therefore carry these matches in K.

```
(−1,j) → (0,j+1) → (1,j+2)
(i,−1) → (i+1,0) → (i+2,1)
```

Row indices are modulo l and columns modulo k. Each complete match keeps its colour by the claw orbit. For instance at centre a, changing the base branch of A,b,R to b stays on the same orbit of windows.

# 08   The other two host matchings

We must also use the third row pair of the light table. With the convention of Section 4, receiver row 1 is R and row −1 is L. Since bⱼ meets Rⱼ₋₁ and Lⱼ₊₁ we have

```
(1,j) = Rⱼ₋₁       (−1,j) = Lⱼ₊₁.
```

Matching Rⱼ₋₁ to Lⱼ₋₂ and transposing gives two forced host matchings.

```
(1,j) — (−1,j−3)       (i,1) — (i−3,−1)
```

We use these edges only in the host. Their colour at ab could differ from K. When k is five and l six take T=(1,−1). The first match joins T to (−1,1), and the second read backwards joins it to (4,1). Row −1 is five modulo six. Distinct neighbours in one column give a quadrangle.

Interchanging ends excludes the other order. Thus a fifteen and an eighteen cannot share a receiver in this manner. We did not use the weights of the other two pentagon edges.

# 09   Two eighteens give six distinct copies

If k and l are both six, apply Section 5 at a and b separately. Each end gives three copies. We must still exclude repetitions between the two ends.

Every copy from a contains a,b and the two row vertices 1 and −1. The latter have indices 1 and 5 in the neighbourhood of a.

In a copy from b the vertex a is a branch. Besides b it meets exactly two opposite rim vertices. Their indices in the row cycle differ by three. Indices 1 and 5 differ by four and cannot both occur. Thus the two families are disjoint as sets of copies.

```
(18,18)   ⇒   P ≥ 6
```

The six copies may share vertices. We count distinct sets of ten vertices without requiring vertex disjointness.

# 10   A forbidden match at equal periods

Assume k=l. Put Z=(2,−1). We show that Z cannot meet any indexed cell of row 1. Write v for the parent of column −1 and u for the parent of row 2. The table gives the internal vertices of a path from (1,j) to Z.

```
k        j          internal vertices
5,6      0          (2,1), u
5,6      1          (−2,−1), v
5,6      2          (−1,−1), v
5,6     −1          v
5       −2          (−1,0), (0,1)
6       −2          (−1,1)
6        3          (0,2), (−1,1)
```

All edges follow from Sections 7–8 or incidence with a row or column parent. For example, in the entry for −2 at period five the outside steps use the two shifts by minus three and the middle step is an axis match.

Each path has length two or three with distinct vertices. An additional edge closes a triangle or quadrangle. The argument is invariant under simultaneous sign reversal and transposition.

# 11   New rows and columns are compulsory

The match from column −1 to column 0 in K includes (1,−1) to (2,0). Read it as a match from row 1 to row 2. The column index goes from −1 to 0. Since the entire cycle has the same colour, some step enters column −1.

```
(1,X) → (2,−1)       X outside the indexed columns
```

Section 10 puts X outside the k indexed columns. Both rows 1 and 2 are active at X, the second by the same permutation cycle. Reversing signs gives an external column Y active at rows −1 and −2.

Transposition also gives external rows. We allow X and Y to coincide. In that case the extra column must support both directions at once.

Any external line has at least six darts. The count below needs a stronger restriction when there is only one such line.

# 12   When only one extra column occurs

If X is the only external column, it uses at least rows 1,2,−2,−1. A total of eight would use exactly those four. Each link weighs at most four and at least three when positive, so there are two links of weight four. By Section 11 they go to columns −1 and 1.

The two permutations are inverse since the row arcs at a fixed column occur in opposite pairs. Let p be the permutation from X to −1. The two external matches require

```
p(1) = 2       p(−2) = −1.
```

Fixed points and transpositions are forbidden, forcing p(2)=−2 and p(−1)=1. The last step joins (−1,X) to (1,−1). Section 8 already gives the latter its unique match in row −1 within the indexed columns, a contradiction.

The sole external column must therefore cost at least ten. Two or more cost at least twelve. By transposition the external rows also cost at least ten.

# 13   A lower bound on the receiver

Row 0 has at least k active cells. Row 1 has a cycle of k undirected edges in its column graph since all its matches with row 0 belong to K. This simple graph must also contain X with degree at least two, giving row total at least 2k+4. Likewise for row −1.

Row 2 already has cells at 0 and ±1 from the axial column matches. It also has a cell at X and costs at least eight. The same holds at −2. Period six has the additional row 3 costing at least six. Adding external rows from Section 12 gives

```
2w ≥ 2k + 2(2k+4) + 16 + 6(k−5) + 10
(15,15)   ⇒   w ≥ 32
(18,18)   ⇒   w ≥ 38.
```

With two eighteens the receiver weighs at least 38 and scores only 34 under Study 876, Section 15. The old score is 200+140+34=374, below 394 even when Petersen copies are allowed. We next strengthen the bound for two fifteens.

# 14   Three consecutive links for two fifteens

Let k=l=5. Orient three row links in K in the following order. Each contains the two steps from column −1 to 0 to 1 because the vertical axis matches of Section 7 have colour K.

```
1 → 2 → −2 → −1
```

Closing in three steps would match (i,1) to (i+1,−1). Section 8 has already matched it to (i+2,−1). Each link thus weighs at least four. Call 2,−2 the inner rows and 1,−1 the outer rows. Rows beyond the five are called external.

At an inner row with just two links the incoming and outgoing column permutations agree along the chain. At that row the reverse of each arc must come from the other link since neither permutation has a transposition.

If row 2 costs eight, both links weigh four and propagate the same four-cycle. These two steps form a triangle with the edge between their endpoints supplied by Section 8. Sign reversal covers the other inner row.

```
(1,1) → (2,t) → (−2,−1)
```

Both inner rows cost at least ten. At ten there is no room for a third link of cost three or more. The two permutations coincide and are five-cycles.

# 15   When both inner totals are ten

When both inner rows cost ten, a single five-cycle gives all three links in Section 14. Write it as

```
−1 → 0 → 1 → Y → X → −1.
```

The first link matches (1,X) to (2,−1), so X is external by Section 10. The last matches (−2,1) to (−1,Y). Sign reversal gives the same conclusion for Y. The five-cycle makes X and Y distinct.

Both outer rows use X and Y. In each column graph we need at least three edges beyond the original pentagon. Both new vertices have degree at least two and at most one edge joins them. Each outer row therefore costs at least sixteen.

Including row 0 and the external rows gives

```
2w ≥ 10 + 10 + 2 × 10 + 2 × 16 = 72.
```

If both inner totals are at least twelve, the outer bound of fourteen from Section 13 gives the same conclusion.

# 16   Three unequal residual weights

Suppose just one inner row costs ten. Assume w at most 35 and reflect so row 2 costs ten. Row totals are even and the following minima use up the entire budget of seventy.

```
row       0     1    −1     2    −2    external
total    10    14    14    10    12       10
```

Row 0 sends five to each outer row. Row 2 sends five to each of 1 and −2. Row −2 has seven left. Giving all seven to −1 would leave unequal lengths five and seven at a row with just two links, violating Section 14. It must give four to −1 and retain three.

```
row       1           −1           −2
left    14−5−5=4    14−5−4=5    12−5−4=3
```

No residual can split into two positive links since each is below six. The residuals differ, so none can be paired with another. The external rows must cost at least twelve, a contradiction.

```
(15,15)   ⇒   w ≥ 36
```

Two fifteens can still score 394 under the rules of Study 876, but only in the flat class paying 34 on the receiver.

# 17   Two switches from a pair to a long orbit

Write (i,r,j,s) for the dart from (i,j) to (r,s). R advances columns on a row pair, S advances rows on a column pair and L reverses. By Study 875, Sections 4–6, a lap is RSL and switches are RL or SL. Compose from right to left.

The start has degree two in K. Take one of its darts and perform two switches.

```
(0,1,0,1)   →   (1,0,0,−1)   →   (1,2,−1,0)
```

At T=(1,−1) the last dart advances in one lap to (1,0,−1,−2). A second lap returning to label 2 requires adjacency of (1,−2) to (2,−1), forbidden in Section 10.

The orbit at T has length at least three. Sign reversal gives another at (−1,1). These are different pentagons, both in the component of the initial pair. The direction here is from a pair to a long orbit, whose length need not equal three.

# 18   What a twelve forces across the pentagon

Return to H=a,A,x,B,b. Now assume only that xA weighs 12 with long end x. Study 874, Sections 8–10 gives four groups of children on A,B,C,D at x with indices modulo four. Matches from A preserve indices, while B to C, C to D and D to B advance one. Put a=A₀ and b=B₀.

In row A of the opposite base ab the cells at B,C₁,D₃ are x,A₁,A₃ respectively. Consecutive children on the claw A,b,C₀ centred at a include

```
A₃, B₃, B, x, C, C₁, A₁, D₁, μ(b,D₁).
```

The central window comes from a state of the initial colour. Sliding on the claw makes the new column μ(b,D₁) active in row A. Reversing indices and interchanging C,D gives μ(b,C₃).

Both new points are outside the structure and distinct. The far pairs of Study 874, Section 9 have no internal meeting. The next section details the distinction.

# 19   Five positions in each direction

In detail, D₁ and C₃ have common neighbour B₂. A new common meeting with b would give a quadrangle with B₂. Thus row A on ab has at least five active cells.

Study 874, Section 10 gives a full subtable of size three by four at xB even when its total weight is greater. Rebase at B and repeat Section 18. Column B at ab also has at least five cells. Both dimensions are therefore at least five.

By Study 875, Sections 15–17, at weight at most 21 at least one dimension is at most four. Together with Study 876, Section 14, this gives

```
w(ab) ≥ 22       w(Aa) ≠ 12       w(Bb) ≠ 12.
```

So the only possible other twelve on H is xB. Two twelves must share the long endpoint. This also excludes separated twelves.

# 20   A further restriction at period seven

If Aa or Bb weighs 21 with both xA and xB weighing 12, then ab weighs at least 28. First consider the shape. Study 875, Sections 16–17 excludes weight 21 with both dimensions at most five.

The larger dimension has six or seven positions. Six vertices with seven links were excluded there. When every vertex has two links, the same permutation propagates along each cycle. A hexagon costs a multiple of six and each triangle costs at least twelve to avoid a host triangle. Seven vertices allow only seven links of weight three. There is no triangle, leaving a seven-cycle.

Thus the table is cyclic of size three by seven. Its short period meets the twelve, so its long end faces ab. The reverse operation of Study 874, Section 11 still applies. Two original claws contribute seven edges each and two groups of reverse meetings seven each, since adding two modulo seven agrees with neither zero nor subtracting two.

```
w(ab) ≥ 2 × 7 + 2 × 7 = 28.
```

# 21   Reallocating points at the short end

We seek at least 2,400 points per incidence of an open component with a support edge. Each used pentagon through that edge contributes d labels of this colour, totalling 2w. We can redistribute points within a table to lower the largest five-edge sum.

For a fifteen or eighteen, mark a position if its pentagon meets a twelve at the short end. The k positions are the k columns of the light table. Each has three cells of degree two, giving six labels.

Two consecutive positions cannot both be marked. Their column link and the base form a claw of this colour at the short end. Rebasing on another branch gives a pentagon using both twelves in this colour. They would meet at their short ends, contrary to Section 19.

Thus at most two of five or three of six positions are marked. Lower their scores and make up the difference elsewhere. Six labels per column give the floors

```
15     6 × (2 × 65 + 3 × 90) = 2,400
18     6 × (3 × 58 + 3 × 76)    = 2,412.
```

# 22   Mark capacity at the receiver

Now pass only a marked fifteen to the edge at its long end. Specifically, a pentagon traversing a twelve, a fifteen and the receiver in order gives the label a deduction on the receiver. Count the two ends independently.

At a fixed end each contributing fifteen has an entire row for the receiver in its three-by-five table. Each of the five cells has two labels. At most four of the ten labels are marked since the row visits at most two marked positions.

A grid edge at the receiver supports at most one label from a fifteen at a fixed end. If one cell corresponds to a fifteen, the other corresponds to a partner on the same claw. Section 4 makes that partner weigh at least 25.

Let u count sources and m deductions at this end. We obtain

```
10u ≤ w       m ≤ 4u       w ≤ 29  ⇒  m ≤ 8.
```

If both ends mark one label, two fifteens share a receiver on the same pentagon. Section 16 forces weight at least 36. In the range from 25 to 35 no label is charged twice.

# 23   The complete scoring rule

Use these scores per open label on each base. Degree always means total degree in this colour. For fifteen and eighteen the two entries mean marked and unmarked at the short end. Write m for the number of deductions received as in Section 22.

```
w                           d = 2         d ≥ 3
12                           100            —
15                         65, 90           —
18                         58, 76           —
20   cyclic                   60            —
20   complete link            70            54
21                            58            —
22, 23                        55            54
24                            50            50
25      m = 0,1            50, 44           50
26–35   m = 0,1            50, 43           50
30   all active d = 3          —            40
≥36                           34            34
```

The special rule at thirty takes precedence. Any deduction comes from a source giving degree two at that cell. At weight at least 36 the score is always 34.

Even if both ends mark a label, it must fall in the last class, where there is no further deduction.

# 24   The floor for every incidence

Section 21 covered fifteens and eighteens. Multiply the other constant scores by 2w. The complete-link twenty has eight cells each of degrees two and three. Weights 22 and 23 have at least 13 and 7 cells of degree two, respectively, by Study 875, Sections 16–18.

```
16 × 70 + 24 × 54 = 2,416
44 × 54 + 26      = 2,402
46 × 54 + 14      = 2,498
```

At 25 through 29 there are at most sixteen deductions in all. Deduct six per mark at 25 and seven otherwise.

```
2,500 − 6 × 16 = 2,404
2,600 − 7 × 16 = 2,488.
```

From 30 through 35, apart from the special thirty, every label earns at least 43 and the total is at least 86w.

Thus every open incidence earns at least 2,400 points.

# 25   Pentagons with two twelves

Fix a transposition label and sum its five scores. With two twelves Section 19 puts them at xA and xB. Call Aa and Bb the side edges and ab the receiver. The twelves contribute 200.

A heavy next to a light scores at most 58. A cyclic four-by-five table lacks period three and weighs too little for a long end. A complete-link table has three partners on the shared row. These persist after rebasing, while a light table permits only two.

Two fifteens require a receiver of weight at least 36. With just one fifteen, the other side cannot be an eighteen. If it is a twenty-one, Section 20 gives receiver weight at least 28 and score at most 43. Otherwise the other side scores at most 55.

```
200 + 65 + 65 + 34 = 364
200 + 65 + 58 + 43 = 366
200 + 65 + 55 + 44 = 364
```

Without a fifteen but with an eighteen or twenty-one, the receiver weighs at least 24 and the sum is at most 366. Otherwise both sides score at most 55. The opposite edge weighs at least 22 and also scores at most 55.

```
200 + 3 × 55 = 365.
```

# 26   Exactly one twelve

Let xA be the unique twelve with long end x. Now xB weighs at least 24 and ab at least 22, leaving only Aa and Bb for further lights.

With no other light, the neighbours of the twelve score at most 58 each and the other two at most 70 each. If the sole extra light touches the twelve, its short end is marked and it earns at most 65.

```
100 + 2 × 58 + 2 × 70 = 356
100 + 65 + 2 × 58 + 70 = 351
```

If the sole extra light is separated from the twelve, every heavy touches a light and xB earns at most 50. With two extra lights, Aa must be marked and ab is at its long end.

```
100 + 90 + 50 + 2 × 58 = 356
100 + 65 + 90 + 2 × 50 = 355.
```

All these cases are below 366.

# 27   Pentagons without twelves

Each light needs a heavy at its long end. Each heavy has just two endpoints, so there are at most three lights. With three lights, both heavies must meet some long end and therefore weigh at least 24. One heavy receives two long ends. Sections 8, 13 and 16 give weight at least 36 there.

```
3 × 90 + 50 + 34 = 354.
```

With two lights, at least two different heavies touch a light and the remaining one scores at most 70. With one light its two neighbours also earn at most 58. Without lights simply add.

```
2 × 90 + 2 × 58 + 70 = 366
90 + 2 × 58 + 2 × 70 = 346
5 × 70 = 350.
```

Together Sections 25–27 bound a transposition label by 366. Of the three previous equality patterns two fifteens remain unresolved, but they earn at most 364 under the new rule.

# 28   First global bound

Choose one label group on H. Write f,b,l for the numbers of fixed labels, labels in transpositions and labels in longer orbits. Let Q(H) total all open label scores on the five bases. Long orbits score at most 54 per base.

```
f+b+l = 55       b even       l = 0 or l ≥ 3
Q(H) ≤ 366b + 270l       Q(H) + 78f ≤ 19,842.
```

For zero f the odd number l is at least three. Taking three gives 19,842. For positive f use 366(55−f).

Each edge lies on 56² pentagons. Each Petersen copy has twelve pentagons and fifteen support edges. By Study 873, Section 5, rebasing preserves orbits and colour, so the cell and pentagon totals agree. Marks refer to the same pentagons and edges in both counts.

```
h = 92,625 × 56² / 5 = 58,094,400       Σ f = 12P
2,400(I−15P) + 78 × 12P ≤ 19,842h
2,400 I ≤ 1,152,709,084,800 + 35,064 P.
```

# 29   Incorporating hits

We retain M from Study 876. Only pentagons with f zero and l three qualify. Count a start once if the sole triple reaches a transposition on a different pentagon within three switches on one fixed base.

On a miss Study 876, Sections 8–12 permits at most two thirties, all their active cells of degree three. Other weights are at least 36. Each triple label thus earns at most 182.

```
52 × 366 + 3 × 182 = 19,578.
```

When f is zero and l five, all five long labels lie on one five-cycle. Cell degrees at 22 and 23 are at most four. Indeed the larger side has n positions, at most seven links and minimum degree two. For n at most five the maximum is at most four. Otherwise it is at most 14−2(n−1), again at most four.

Cell degrees at 20 are at most three as well. Hence the five-cycle earns at most 50 per base and the pentagon at most 19,550. For l at least seven Section 28 suffices. With δ indicating a counted start this gives

```
Q(H) ≤ 19,578 + 186f + 264δ.
```

# 30   Two thresholds and a local bound

Sum Section 29 and restore support edges of the closed components.

```
2,400 I ≤ 1,137,372,163,200 + 38,232 P + 264 M.
```

With no copies, Section 28 and this inequality imply

```
I ≤ 480,295,452
M = 0             ⇒    I ≤ 473,905,068
I ≥ 480,000,000   ⇒    M ≥ 55,408,473.
```

The first cap in Study 876 was 514,087,028. The decrease is 33,791,576. We can also combine Section 6 with both estimates. Round up each expression below and take the maximum with zero.

```
P ≥ W₁₈ / 180
P ≥ (2,400 I − 1,152,709,084,800) / 35,064
P ≥ (2,400 I − 1,137,372,163,200 − 264 M) / 38,232
```

A single eighteen already gives three copies by Section 5. Section 17 starts at a transposition. Its two destinations do not automatically count toward M or toward P.

# 31   Independent graph checks

The program examples.py starts with Sections 7–8, adding only the edges prescribed by the two branch systems. Use every cell with row or column index in 0,1,−1. It checks common-neighbour counts for every pair and walks six steps at each claw, deduplicating by sets of ten vertices.

```
k,l      vertices    edges     Petersen     blocked tests
5,5         33         78           0             20
6,6         41         99           6             24
```

Both mixed orders give quadrangles. With equal periods the code checks the indicated lap steps and forbidden matches. The table concerns partial graphs on the prescribed edges. The 33-vertex example lacks the external cells required by Section 11. It cannot establish realizability of the two fifteens in a Moore graph.

For two fifteens at weight at most 35, check.py finds four numerical row profiles before the test of Section 15 and none after it. Of 537,824 five-edge words, a relaxation retains 83,843 with 25 attaining 366.

# 32   Scope of the formalization

P877.lean uses Std in Lean 4.19.0. The build log lists dependencies of 54 theorems. The audit allows only propositional extensionality, choice and quotient soundness.

Six.three constructs three induced Petersen embeddings from a supplied 22-point frame in a simple triangle-free graph and proves disjointness off the common claw. Six.separate checks distinction across ends and Six.multiplicity the bound from supplied record counts.

Corner and Outside check coordinate conflicts, forbidden matches and external positions. Five checks propagation, the triangle, two new positions and row budgets. Width, Price and Global check positions, scores and the aggregate formulas on lists of records.

The paper still supplies the passage from a Moore graph to the inputs, including light-table classification, claw rebasing, axis alignment, construction of row records, geometry at twelve and twenty-one, the adjacency conditions in the price cases and identification of the sums. There is no end-to-end formalization from the Moore axioms.

# 33   The remaining pair of fifteens

Even allowing Petersen copies, only two fifteens remain of the three previous equality patterns. Their receiver must weigh at least 36, have active positions outside the five indexed rows and columns and carry long orbits of the initial colour at two specified cells.

A next test is weight 36. If rows 2 and −2 both cost ten, Section 15 forces rows 1 and −1 to cost sixteen each. The full argument also applies to columns. Completing both sets of permutations must give exactly the same grid edges.

Excluding simultaneous fifteens would still leave configurations below the previous cap. Positivity of P remains open here, as does the existence of a degree-57 Moore graph.

## Inputs from the series

Study 872, Sections 2–4 and 10–13. Study 873, Sections 3–7 and 13–14. Study 874, Sections 5–13. Study 875, Sections 4–6 and 15–20. Study 876, Sections 8–22.
