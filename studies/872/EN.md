# Hexagon flips and the Petersen component gap

*Study 872   ·   From branch exclusion to a component count*

Zijia Zhang  ·  2027-01-01  ·  Working paper, not peer reviewed

Research, writing and formalization assisted by ChatGPT.

Let G be a hypothetical Moore graph of degree 57 and diameter two. On its unoriented hexagons, keep a pair of opposite edges and reconnect their ends. Each hexagon has three neighbours this way. Write F for this graph and P for the number of Petersen vertex sets in G.

## Main theorem

Exactly P components of F have order ten, each isomorphic to the Petersen graph. Every other component has girth at least nine and order divisible by ten and at least 270. If c counts all components, then

```
270 c ≤ 2,662,660,000 + 260 P.
```

Thus 9,861,704 components would suffice for positivity. We also give an exact formula using only balls of radius four.

The key is to follow the edges of G actually used by one component. A vertex with just four used edges forces a four-element orbit of transport on three branches and a subgraph on 21 vertices. That subgraph limits the contacts of every outside vertex.

Whether c reaches the threshold and whether P must be positive remain open here. Section 19 separates the Lean results from the arguments on paper.

# 02   Extending a hexagon to nine vertices

Until numerical specialization we use ordinary simple graphs without triangles or quadrangles, with a unique common neighbour μ for each distinct nonadjacent pair. For a degree 57 Moore graph this follows by expanding two levels from one point without repetitions. There are 1 + 57 + 57 × 56 vertices.

Label a hexagon cyclically from 0 to 5. Any chord gives a short cycle. Add the common neighbour of each opposite pair, labelled in turn 6, 7 and 8.

```
6 ↔ {0,3}       7 ↔ {1,4}       8 ↔ {2,5}
```

These points are outside the cycle. If one also met a third cycle point it would meet a neighbour of one of its first two contacts, giving a triangle. This also rules out coincidences. Two adjacent new points would make a quadrangle with a cycle edge.

Write Q for the induced graph. Call the three degree-two vertices tips and the six degree-three vertices the core. The core recovers the original hexagon, so a hexagon, its nine-set and its unlabelled Q are interchangeable. Adding a vertex joined precisely to the tips gives Petersen. For instance 0,1,2,3,6 is a pentagon, its complement is another pentagon, and the matching between them is in star order.

# 03   What a flip changes

Remove tip 6 and insert z = μ(7,8). There is no common neighbour of 7 and 8 in Q, so z is new. It misses 1,2,4,5 by the triangle condition. It also misses 0,3 by the quadrangle condition through 7 and either 1 or 4.

```
New core     1  2  8  5  4  7
New tips     0  3  z
```

Deleting z recovers 6 via 0 and 3. Rotations give the other two moves. They discard different old points and insert points outside Q, so the three neighbours are distinct. F is simple and cubic.

The diagram keeps two horizontal edges. The two vertical paths are replaced by the crossed pairing. The successor of Study 471 uses all three pairs of tips at once. A flip uses just one pair.

# 04   Ten-vertex components and the total size

A move closes if the removed and inserted vertices are adjacent. The nine-set together with the new vertex then induces Petersen. Both other flips insert the same vertex by uniqueness of common neighbours. Every Petersen copy containing the hexagon must contain its tips and this tenth point.

Deleting any vertex of a copy gives Q. Label the state by its omitted vertex. Its three flips omit precisely the three neighbours of that vertex. Thus the ten states form an entire component. All moves in every remaining component are open. Call these components open.

Call two edges far if they induce just those edges on their four endpoints. There are two cross pairings. Use the unique two-step paths for each pairing. Their midpoints are distinct and outside the four vertices, giving precisely two hexagons. Each hexagon is counted three times.

For an edge uv remove both closed neighbourhoods. Each of the remaining 56² vertices has one neighbour on each side and internal degree 55. This counts the far partners per edge and the total number T of states.

```
56² × 55 / 2 = 86,240
T = 92,625 × 86,240 / 3 = 2,662,660,000.
```

# 05   Charts along a nonbacktracking walk

Repeat a cyclically nonbacktracking closed walk in F periodically. At step i remove rᵢ from Qᵢ and insert tᵢ. The next move cannot remove tᵢ. It must remove one of the two neighbours of rᵢ in Qᵢ. Call the other sᵢ.

```
Qᵢ       6 = rᵢ     0 = rᵢ₊₁     3 = sᵢ
Qᵢ₊₁    6 = rᵢ₊₁   7 = tᵢ       8 = sᵢ
```

Choose the numbering independently at each occurrence. Rotate to fix 6, use a half turn to fix 0, then reflect fixing 0 and 3 to place 7. Repeat the choices by position in the walk. No automatic return of transported coordinates is required.

Both r and t walk along edges in G, with the cross incidences below. Removals two steps apart are distinct because the first point is absent from the intervening state. By the flip rule, tᵢ₊₁ meets both tᵢ and sᵢ.

# 06   Two restrictions on return times

On an open walk, for each j from 0 to 3 we have

```
rᵢ ≠ tᵢ₊ⱼ       tᵢ ≠ rᵢ₊ⱼ.
```

For the first inequality, the new point is outside. Returning next would close that move. Returning after two steps makes rᵢ adjacent to sᵢ₊₁, a triangle with rᵢ₊₁. After three steps, rᵢ and rᵢ₊₂ would have common neighbours rᵢ₊₁ and sᵢ₊₂. These cannot coincide since the former has left Qᵢ₊₂.

For the second use freshness and nonbacktracking first. At j equal to 2 the tips rᵢ₊₁ and tᵢ in Qᵢ₊₁ would be adjacent. At 3 they would have a common neighbour rᵢ₊₂ inside that state. Both violate the tile adjacency table.

For period n, the point tᵢ is absent from both Qᵢ and Qᵢ₊ₙ. It must be removed in between, say at i + dᵢ. Apply the first inequality from that removal to the insertion one period later, and the second within this period. Thus

```
tᵢ = r(i + dᵢ),       4 ≤ dᵢ ≤ n − 4.
```

# 07   Excluding eight and fixing the next two lags

For n at most ten the lags lie in 4,5,6. Any increase makes an edge between insertions join removals two or three steps apart, a triangle or quadrangle. Choose lags periodically. They must be constant, say k.

For k equal to 4 or 5 we have sᵢ = s(i+k+1). Indeed sᵢ differs from the next removal and cannot leave at the second or third step by short cycles. For k equal to 5 the fourth removal is tᵢ₋₁, another tip in Qᵢ not adjacent to rᵢ.

Step k removes tᵢ, also distinct from the original sᵢ. Then sᵢ is still present and adjacent to tᵢ₊₁, the current removal. Its other neighbour tᵢ₊₂ differs from sᵢ by freshness at step i+2. This proves the equality. Short cycles forbid repeats of s at gaps one and two.

The periods n and k+1 of s cannot have gcd one or two. This excludes lag 4 at periods 8 and 9, and lag 5 at period 10. Lag 6 would put a five-edge nonbacktracking path from 6 via 0 to 7 in Qᵢ₊₁. Its vertices are the next six removals since subsequent insertions cannot leave early. The adjacency table in Section 2 has no such path.

```
n = 9  ⇒  k = 5,   sᵢ = sᵢ₊₃.       n = 10  ⇒  k = 4.
```

# 08   Nine-cycles and three-cycles at claws

At period nine the next five removals in Qᵢ₊₁ follow the only possible path.

```
6 → 0 → 5 → 4 → 7        sᵢ, sᵢ₊₁, sᵢ₊₂ = 8, 3, 1
```

The last position follows from the remaining neighbour of 0. The three s meet 2 and repeat every three steps. Uniqueness fixes their centre x. The nine removals are distinct since the shorter arc between two positions has length at most four and a repeat would force reversal or a short cycle.

Write A,B,C for the three neighbours of x and call their neighbours other than x children. The child sets are pairwise perfectly matched by taking the common neighbour of a child and another parent. The r follow these groups cyclically. One lap induces a permutation on the A group. Return takes three laps.

Conversely a three-cycle gives nine children. Five consecutive children together with the four claw vertices give Q. Matching uniqueness forbids the first child from meeting the fifth or sixth. Sliding one step is an open flip. All nine windows differ.

# 09   Ten-cycles and pentagon transpositions

At period ten the lag is four. In Qᵢ₊₁ the next four removals occupy 6,0,1,7, leaving the pentagon 2,3,4,5,8. The next state loses exactly the first vertex of this path and gains the last vertex of the next path. Thus the pentagon stays fixed.

The ten removals are distinct by the short-cycle argument up to distance four. At distance five rᵢ₊₅ equals tᵢ₊₁ and cannot equal rᵢ. Each removal attaches to one pentagon vertex. Successive attachments must be two apart on the pentagon and cannot immediately reverse, by the triangle and quadrangle restrictions.

Each pentagon vertex has 55 outside neighbours. Two groups two steps apart are perfectly matched since the common neighbour of an outside point and the target vertex cannot be on the pentagon. One lap in star order gives the transport permutation of Study 406. The ten removals return after two laps.

Conversely take any transposition. Four consecutive points with the pentagon form Q, and sliding gives ten distinct states. The leaving and entering points cannot be adjacent because the entering point already matches a different point in the leaving group.

# 10   All tracks through a fixed claw or pentagon

The converse constructions work for longer periods. Choose one start and orientation for each unordered claw or pentagon. Other choices conjugate or invert the permutation. An orbit of length l gives 3l or 5l windows respectively.

A claw has no fixed point because of triangles. A two-cycle gives six children, and the first point of a five-point window meets the incoming point, so the move closes. A pentagon fixed point also closes. Other orbits have open windows. The children in a window form a path, determining its orbit and position once the claw or pentagon is fixed.

Each core point of Q and its three neighbours give a claw whose deletion leaves a five-point path. Q has six pentagons, each using one tip and a three-edge arc between its neighbours. Removing a pentagon leaves a four-point path. The child paths follow A,B,C,A,B or four successive positions in star order. Matching gives unique continuation.

An open component of n states therefore has 6n incidences of each kind. Pentagon tracks give divisibility of 6n by five and cubicity makes n even. For nine- and ten-cycles the fixed part is the intersection of the windows, so Sections 8 and 9 have no multiplicity.

```
10 ∣ n.
```

# 11   The reverse transition on a branch pair

Fix an open component. Its support U is the union of the vertices and edges of its tiles. Degrees below refer to U. If x is a tip, flipping a different tip makes x a core point while preserving both edges. Thus every used edge occurs in a claw centred at either prescribed end.

In a window of the claw xABC write the child path as a,b,c,a′,b′ in order. Flip tip C, inserting t = μ(a,b′). The new tips are x,c,t. Flip c to insert D = μ(x,t).

D cannot be A or B since t meets neither. Nor is it C, since then the first move would close. The new claw is xABD with path a′,b′,t,a,b. The two matching edges between A and B remain intact in reverse order.

Repeating on the same pair returns the original window. This gives a pairing for each specified AB. The branch D may depend on the window and cannot yet be treated as constant.

# 12   When the reverse is forced

At x in U call the unordered triples of branches occurring in its claws faces. Every used pair belongs to at least two faces. Fix a branch A. For each face through A join the other two branches to form a simple graph, omitting isolates. Its minimum degree is at least two.

If this graph has three edges it is a triangle on B,C,D. Use the matchings from A to identify labels. Write f,g,h for the matches from B to C, C to D and D to B. Choose a used orbit on ABC with label set S. On S the map f acts cyclically.

```
aᵢ — bᵢ — c(f i) — a(f i) — b(f i)
```

For AB the replacement in Section 11 can only be D. Its child meets aᵢ and b(f i), so h(i) = f(i). For AC take the window in the opposite direction. The replacement child meets cᵢ and a(f i), hence g(i) = f(i).

An orbit of length three would now return along B,C,D,B in three steps, forming a triangle. Thus every orbit through a branch in precisely three faces has length at least four.

# 13   Four used edges force order four

If x has degree four in U, all four possible faces occur. Each pair of an initial face needs a second face and has only one choice. Section 12 now applies at every branch.

Apply the reverse transition to BC. The old path and the incidences of the replacement child are

```
bᵢ — c(f i) — a(f i) — b(f i) — c(f² i)
bᵢ — d(g(f² i)) — c(f² i).
```

Consequently h(g(f² i)) = i. Both g and h equal f on this orbit, giving f⁴(i) = i. By the lower bound its length is exactly four. We could start with any used orbit.

We get 21 vertices in U. Take x, its four neighbours and the four corresponding children in each branch. The ABC windows supply three groups and their matches. All replacement windows at AB and AC supply the D group and the remaining matches.

Label by integers modulo four. Matches from A preserve labels. Each of B to C, C to D and D to B adds one. The six matchings are saturated, so no extra cross edge is possible. A group is independent and a parent cannot meet another group. This 21-vertex graph is induced and the four parents have degree five in it.

# 14   At most two contacts from outside

Two contacts of an outside vertex in this 21-vertex graph must have distance at least three, to avoid a triangle or quadrangle. The centre and each parent reach every vertex in at most two steps. Only the sixteen children need inspection.

The table lists every point not reached in two steps from a given child. Subscripts are modulo four. Rotate B,C,D for the other rows.

```
A(i)    B(i+2)    C(i+2)    D(i+2)
B(i)    A(i+2)    C(i+3)    D(i+1)
```

For instance B(i) reaches C at i+1 directly and at i and i+2 via A and D. The three entries on the right in each row reach one another in at most two steps. This proves the two-contact cap. Lean checks the full table on all 21 positions.

In particular no two degree-four vertices in U are adjacent, since each has four neighbours of degree at least five. If U consisted of these 21 points, all sixteen children would have degree four and some would be adjacent. Hence U has outside vertices.

# 15   Charging each vertex by orbit lengths

For x in the support let w(x) sum the permutation lengths of all claw orbits centred there and belonging to the component. An orbit of length l has 3l windows, exactly l with a specified branch as the third tip. For a fixed pair of branches these windows pair off by Section 11.

Summing over pairs counts each length three times, so 3w(x) is even. Summing over centres counts the six core points of every state. Thus

```
w(x) ≡ 0  (mod 2),        Σ w(x) = 2n.
```

Write d for the degree of x, m for its number of faces and p for its used pairs. Each branch occurs, and its graph in Section 12 has minimum degree two. It therefore meets at least three other branches and belongs to at least three faces. Each pair occurs at least twice.

```
d ≥ 4,      3d ≤ 2p ≤ 3m,      w(x) ≥ 3m.
```

Degree four gives four faces with orbit lengths four, hence weight at least 16. For d at least five, m is at least six since d = m = 5 would force 2p = 15. With six faces there are 18 branch incidences, so some branch occurs just three times. By Section 12 at least one orbit has length at least four. Parity now gives w(x) at least 20.

# 16   How many support vertices are needed?

Let a count degree-four vertices of U and b all others. First suppose a = 0. Any vertex and its first two layers contain at least 1 + 5 × 5 points by girth. Equality at 26 vertices forces degree five everywhere and a unique common neighbour for each nonedge.

The adjacency matrix M would satisfy M² = 4I + J − M with J all ones. The orthogonal complement of the constant vector has dimension 25 and possible eigenvalues (−1 ± √17)/2. Integral trace forces equal multiplicities, impossible in odd dimension. Thus b is at least 27.

For positive a take the 21-vertex graph of Section 13. The nonempty induced graph on the outside has minimum degree two. Its degree-two points come from degree-four points of U and are independent. From one such point two layers give at least seven points. In their absence they give at least ten.

Seven is impossible. At each point the sum of neighbour degrees is at most six. The maximum degree is three, and every degree-three vertex meets only degree-two vertices. The two sides cannot sum to seven with equal degree totals.

Hence a + b is at least 29. At any higher-degree point each degree-four neighbour uses three other higher-degree points. These triples are disjoint by the quadrangle condition. If b were at most 14, each higher-degree point could meet at most four degree-four points, giving a ≤ b, a contradiction. Hence b ≥ 15.

# 17   From one component to the whole graph

Section 15 gives 2n ≥ 16a + 20b. Without degree-four points this gives n at least 270. Otherwise a + b ≥ 29 and b ≥ 15 give

```
n ≥ 8(a+b) + 2b ≥ 8 × 29 + 2 × 15 = 262.
```

By Section 10 the order n is divisible by ten and hence at least 270 here too. This excludes all other components of order ten. Summing over the components proves the main theorem.

```
T ≥ 10P + 270(c − P).
270 × 9,861,703 + 190 = T.
```

## An exact radius-four test

For a state H of F let B₄(H) contain all states at distance at most four, including H. In an open component nonbacktracking paths of length at most four cannot collide, since that would give a cycle of length at most eight. Edges within the fourth layer do not change the count of 46. A Petersen component gives 10.

```
1 + 3 + 6 + 12 + 24 = 46
360 P = Σ_H (46 − #B₄(H)).
```

One such ball with fewer than 46 points therefore suffices. Both this local test and the component threshold still need an existence argument.

# 18   Two independent enumerations

Starting at each candidate tip and two neighbours, the program picks two matching edges and fills the other tips. Each nine-set must be seen three times. It constructs the flips, checks reversibility, and verifies the adjacency of omitted vertices in every closed component.

One enumeration lists simple cycles up to length ten in the remainder. The other uses only claws and pentagons in the host, testing first returns after three or five matching steps per lap. Both give the final two columns for open cycles. P counts copies and T counts tiles.

```
Host           T       P       C9      C10
Petersen      10       1        0        0
Degree 7    5250     525        0        0
 3 orig    49912       1      169      101
 3 edit    49887       0      168      100
14 orig    52114       1      266      183
14 edit    52127       0      265      182
```

The last four rows use two 685-vertex examples from Study 871 and their edits. Missing common neighbours leave moves undefined, so they cannot test the 270 bound. A claw with a nine-point orbit and a pentagon with a ten-point orbit separately give isolated nine- and ten-cycles. Local girth alone permits both.

# 19   Scope of the formal verification

P872.lean uses Lean 4.19.0 with Std alone. Each of 86 theorem reports is audited. No skipped proofs or native computation axioms are used. The allowed foundational axioms are propositional extensionality, classical choice and quotient soundness.

## Directly from local graph axioms

Tile is an induced embedding on nine slots. Theorems turnTile, close and fourthBranch prove replacement, closure and the new branch. Given Section 5 charts, petersenOfShort gives a Petersen witness at any period one through eight. Theorems lagNine, claw, lagTen and companions give the lags, a common centre, path positions and distinct removals.

## Interfaces and arguments on paper

Given matchings and three families of replacement incidences, geometricOrderFour proves return after four iterations. Given the 21-point edge embedding, outsideTwo proves the contact cap. Theorems componentBound and petersenBudget start from explicit inequalities and divisibility assumptions.

The passage to charts, full orbit bijections, construction of replacement incidences and support, spectral exclusion, double counts and assembly are proved in the text. The full graph-theoretic derivation of 270 has yet to be linked end to end in Lean.

# 20   Questions and sources

Let e be the sum of the excess orders of open components above 270. The exact version of the count identifies the missing quantity.

```
260 P = 270 c + e − 2,662,660,000.
```

For small c, minimum sizes alone leave zero possible. A concrete next question is whether the orbit systems viewed from the two ends of a used edge can attain the local minimum weights simultaneously.

In a track centred at x and containing y, a length l contributes 3l windows. In l of them y is a tip, in the other 2l it is core. Counting the same core pairs from y shows that the two length sums on the edge agree. Combining this edge balance with allocation among components remains open.

## Links within the series

Study 406 treats five-step transport on pentagons. Study 461 uses induced matchings to study hexagons. Study 471 takes all three tip pairs for a successor. Studies 870 and 871 supply the matching tables and edits used in the local tests. See the numbered files in the repository's papers directory.

We neither construct nor exclude a degree 57 Moore graph. All numerical claims about such a graph are conditional on its existence.
