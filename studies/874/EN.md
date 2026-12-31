# Joint pentagon counts and bounds on large flip components

*Study 874   ·   Two endpoints and five coupled edges*

Zijia Zhang  ·  2027-01-01  ·  Working paper, not peer reviewed

Research, writing and formalization assisted by ChatGPT.

Let G be a hypothetical Moore graph of degree 57 and diameter two. Each ten-state component of the hexagon flip graph F of Study 872 corresponds to one Petersen copy and conversely. Every other component has at least 760 states, improving the bound of 600 in Study 873.

## Two sufficient conditions

Let P count copies and c count components of F. Sum over undirected edges of G the number of components using each edge. Call this sum I. We obtain

```
760 c ≤ 2,662,660,000 + 750 P
240 I ≤ 129,085,756,800 + 3,504 P
```

Either c at least 3,503,501 or I at least 537,857,321 implies positive P. We do not know whether one of these thresholds must be met.

We record all five edge weights for each label of a pentagon. The two readings of a claw period at a shared endpoint must agree. This compatibility also gives conditional upper bounds on any individual large component.

# 02   States, components and supports

G has 3,250 vertices and 92,625 edges. There are no triangles or quadrangles. Distinct nonadjacent points have a unique common neighbour μ. We recall the inputs from Sections 2–4 and 10–13 of Study 872.

Adjoin to a hexagon the common neighbours of its three opposite pairs. In the resulting induced nine-point graph Q the original points form the core and the new points are tips. A flip removes a tip and inserts the common neighbour of the other two. This reversible operation gives the edges of F on the states Q.

When the departing and entering points are adjacent, the ten points form Petersen. Its ten states indexed by the missing point make up an entire component. Call all other components open. F is cubic with total order

```
T = 2,662,660,000.
```

The support U of K is the union of the vertices and edges of its states. Write s and E for its vertex and edge counts and N for the order of K. Degrees refer to U unless specified. Study 872 gives minimum support degree at least four for an open component and divisibility of N by ten.

# 03   Coordinates at a base edge

Fix xy. Use the neighbours i of x other than y as rows and the neighbours a of y other than x as columns. The cells p(i,a) = μ(i,a) fill the 56 by 56 array outside both closed neighbourhoods. Any two rows and likewise any two columns are perfectly matched.

An edge between cells p(i,a) and p(j,b), together with x,y, the two rows, the two columns and either dashed cell, gives two states related by a flip. Colour the grid edge by their component. Each state with xy in its core uniquely recovers this edge and the choice of cell.

By Section 4 of Study 873 any used xy occurs in a core in the same component. Write w(xy) for the number of grid edges of colour K. Each state has six core edges and each grid edge counts two states. Hence

```
Σ_{e in U} w(e) = 3N.
```

# 04   A shared set of pentagon labels

Each cell determines a pentagon H. Each vertex of H has 55 neighbours off H, called labels there. In star order, adjacency gives a perfect matching between each successive pair of label groups. One lap is a permutation.

```
H = (x, i, p(i,a), a, y)
```

Choose any starting group. Rotation conjugates the permutation and reversal takes its inverse. H with four consecutive labels in star order is a state. Sliding one step is a flip. Each orbit thus belongs to a single component. Write d(K,H) for its total number of labels in colour K, counting all such orbits.

By Section 5 of Study 873, using any edge of H as base, d(K,H) is the degree of the corresponding cell in colour K. Each grid edge is counted at both of its cells. For fixed K we obtain

```
Σ_{H containing e} d(K,H) = 2w(e)
5 Σ_H d(K,H) = 6N.
```

Fixed points correspond to Petersen copies containing H. An open component with positive d has d at least two. The 55 labels on H are shared by all components.

# 05   Two readings at a corner

Write H as x,A,a,b,B. Choose a neighbour C of x outside H. Follow the child matchings of the claw at x with branches A,B,C. This gives one step on matched edges between A and B, with C as third branch.

```
c = μ(C,b)       a′ = μ(A,c)       b′ = μ(B,a′)
t = μ(a,b′)      D = μ(x,t)
```

The same computation is a lap on H. Each column pairs a vertex in star order with its label. Consecutive points in the lower line are adjacent.

```
x       b       A       B       a       x
C       c       a′      b′      t       D
```

Thus C sends (a,b) to (a′,b′) and D sends it back. Uniqueness of the matches gives both directions of this description. Externality follows from the pentagon matchings. In an open component D differs from C.

With xA or xB as base, C reads the same claw orbit containing the matched edge ab. Swapping A and B reverses the order. If a colour has just two labels on H both readings use that pair. Changing the base edge cannot select another orbit at will.

# 06   Balance and light tables

Fix an open component. Join active rows carrying grid edges of this colour between them to form R. Define S on columns likewise. The arcs from column a to column b between two rows are unions of complete permutation cycles. Sliding five children of the claw preserves the component and a two-cycle would close. All lengths are at least three.

The column orbits imply that outgoing arcs at a row do not repeat and their union is closed under reversal. Both links have minimum degree two. The outgoing maps at a degree-two row are inverse, so the forward map stays constant through a degree-two path. Sort the dimensions as m ≤ n. Then

```
m ≥ 3       w ≥ 3n       R = Cₘ  ⇒  w = mn.
```

Call a positive weight below 20 light. For m ≤ 4 and n ≤ 5 the noncyclic case costs at least 20 by Sections 8–9 of Study 873. In the cyclic case the column permutation is a single cycle. Equal periods of three or four violate girth. This leaves n equal to six or both sides equal to five.

# 07   Completing the light classification

If n = 6, the column link has exactly six edges, forming a hexagon or two triangles. Around a triangle the same map repeats. Length three makes a grid triangle and length at least four gives total weight at least 21. A hexagon gives weight 6m, forcing m = 3.

If m = n = 5 a cyclic row link gives 25. Otherwise it has six edges. At weight 18 all six maps have length three. Even row totals force degrees 4,2,2,2,2. The graph consists of two triangles sharing a vertex. In either triangle propagation through the two degree-two vertices repeats the three-cycle and gives a grid triangle.

At weight 19 the five length-three links form an even subgraph, necessarily a pentagon. The remaining link is a length-four chord. At one chord end the two triangles cancel exactly one reverse pair of arcs. The four remaining arcs reverse to the chord map. The triangles share one undirected edge and use four labels. Propagation along both paths leaves only four columns, a contradiction.

Thus the only light tables advance both indices simultaneously. Every cell has degree two.

```
3 × k       k = 4, 5, 6       w = 12, 15, 18
```

# 08   The long and short ends

Write a light edge as xA with three rows B,C,D at x. Index columns Aᵢ modulo k. Call the cells Bᵢ, Cᵢ and Dᵢ. The matches from A preserve labels. Each of B to C, C to D and D to B adds one.

Each used claw orbit at x involving this edge has period k. After transposition the periods at A are three. Call x the long end and A the short end. A pentagon using this table has exactly two labels of this colour and hence one transposition.

We use the two flips of Section 6 of Study 873. Start with five consecutive children. Flip out A, then the middle child. This puts t and z in the support, with z another branch at x.

```
Bᵢ — Cᵢ₊₁ — Aᵢ₊₁ — Bᵢ₊₁ — Cᵢ₊₂
t = μ(Bᵢ,Cᵢ₊₂)       z = μ(x,t)
```

When k = 4, t is Dᵢ₋₁ and the fourth claw BCD also belongs to the component. Any branch can now be the base, up to reversal after relabelling. A degree-four support vertex also forces this 21-point structure by Section 13 of Study 873.

# 09   Two twelves cannot meet at a short end

In the k = 4 structure call a child pair far if its internal distance exceeds two. These are all far partners, up to cycling B,C,D. The three partners in each line are pairwise within distance two.

```
A(i)     B(i+2)    C(i+2)    D(i+2)
B(i)     A(i+2)    C(i−1)    D(i+1)
```

An outside point meets at most two old points, so different far pairs need different common neighbours. Transpose Section 8 at A. The three-cycle on x,Aᵢ,Aᵢ₊₁ requires a meeting of Bᵢ with Dᵢ₊₁. The one on x,Aᵢ₋₁,Aᵢ requires a different meeting of Cᵢ₋₁ with Bᵢ.

One more flip attaches each meeting point to a new neighbour of A. A shared neighbour would give a quadrangle through Bᵢ. Both new neighbours are external. After the second flip the claw at A contains Aᵢ, the adjacent index and the new neighbour.

Thus AAᵢ uses at least five rows at A, namely x, both adjacent indices and two new rows. A short end of weight 12 has only four rows. By Section 5 two consecutive twelves on a pentagon can meet only at their long ends.

# 10   What remains at the long end

Suppose xA has weight 12. Consider xB in the same colour. The four claws of Section 8 already give a full three-by-four table at xB. Use rows A,C,D and the four children of B as columns. Each row pair uses a four-cycle and each consecutive column pair a three-cycle.

Remove these twelve edges from all grid edges of the colour at xB. The removed part consists of whole orbits in both directions by uniqueness of the matches. The remainder still consists of whole orbits on both sides. We do not assume that it extends to a separate flip component.

If nonempty the remainder has link minimum degrees at least two and each link costs at least three. Below twelve it could only have three rows and three columns. The two periods of three would give a triangle. Consequently

```
w(xB) = 12    or    w(xB) ≥ 24.
```

On any pentagon with this colour through xA, the other edge at its long end is one of xB, xC, xD. All three obey the same restriction.

# 11   Reverse steps at periods five and six

Now take k equal to five or six. The point t of Section 8 cannot come from D. The path from Bᵢ via Dᵢ₋₁ reaches Cᵢ₋₂. Via A it reaches Cᵢ. Neither B nor C itself can supply the meeting. Hence z is a new neighbour outside the four branches.

At xB the original claws ABC and ABD each contribute k grid edges. The k reverse operations for BC give k more edges between row C and external rows. Their Bᵢ are distinct. The k further edges for BD use row D instead and are disjoint from the first group.

```
w(xB), w(xC), w(xD) ≥ 4k
```

Here we count distinct edges and allow repeated new branches. Period six already gives 24. For period five we must also compare the external cells of the two sets.

# 12   Fifteen required meeting points

For k = 5 take u(j) on branches B,C,D cyclically, with label 2j modulo five. Indices modulo fifteen visit all fifteen children. Section 11 requires a meeting t(j) for each consecutive pair. Put z(j) = μ(x,t(j)).

```
u(0), u(1), u(2), u(3), … = B₀, C₂, D₄, B₁, …
```

Children two steps apart are adjacent since the branch order reverses and the label increases by four. Equal t at consecutive positions would give a triangle. Nonconsecutive pairs share a branch with two different children. A common t would give a quadrangle with that branch.

In the PDF dashed pairs need meetings and solid chords are child edges. Successive z must also differ or they share two neighbours with the middle child. An odd cycle needs at least three colours. All t lie in the second layer outside the four branches and all z are new first-layer points.

```
s ≥ 25 + 15 + 3 = 43       deg(x) ≥ 7
```

# 13   Paying for external cell degrees

Continue with k = 5. In the table of xB call all rows other than A,C,D external. Each Bᵢ occurs in two consecutive pairs from Section 12, with different z. This gives ten distinct external cells t, each incident with a grid edge of this colour.

Indeed the other child meeting t is in row C or D. Its unique match on B is already present, so it too is a cell at xB. The claw after the two flips uses this child edge, which therefore has colour K.

Let b count grid edges with exactly one endpoint in external rows and r those with both. Section 11 gives b at least ten. Each positive external degree is at least two. Counting the ten original edges separately gives

```
b ≥ 10       b + 2r ≥ 20       w(xB) ≥ 10 + b + r ≥ 25.
```

Cycle the three branches for the other bounds. By Section 12 of Study 873 a five–six adjacency requires a three-by-five table with x of degree five, contradicting Section 12 here. Both degrees at most five were already excluded. Every neighbour of a degree-five point thus has degree at least seven.

# 14   Joint restrictions on five edges

Fix an open label on H and use the weights of its component. Give each edge the following score. Keep period four separate from periods five and six, allowing the latter two to share a class.

```
w             12     15,18     20–23     ≥24
q(w)          10       8         6        5
w q(w) ≥ 120
```

If a light edge occurs then Section 4 gives exactly two labels of this colour. Adjacent light edges agree on the shared period. Two twelves cannot share a short end. A long end of a twelve meets another twelve or weight at least 24. Longer periods at a long end also require at least 24.

Call weights at least 20 heavy. Each light edge switches between short and long, so there is a heavy edge. Three consecutive twelves are impossible. Three twelves split into a pair and a singleton. Both gaps must be heavy since the long end of a 15 or 18 cannot meet a twelve. The isolated twelve forces one gap to weigh at least 24.

With two twelves the only threat to 41 needs two other light edges and one six-point heavy edge. The other light edges forbid this at their long ends. With at most one twelve, direct addition suffices.

```
Σ_{e in H} q(w(e)) ≤ 41
```

# 15   Summing one component twice

Let Q(K) sum scores over all labels of K on all pentagons. Use a single starting group on each pentagon, so it is counted d(K,H) times. The total multiplicity of one support edge across pentagons is 2w(e).

```
Q(K) = Σ_{e in U} 2w(e) q(w(e)) ≥ 240E
Q(K) ≤ 41 Σ_H d(K,H) = 41 × 6N / 5
```

It follows for every open component that

```
200E ≤ 41N.
```

Using only the weight floor of twelve gives N at least 4E from total weight 3N. Coupling the five edges raises this coefficient to about 4.878. The gain is useful in particular when a degree-four point or a twelve is present.

We will also need the reverse estimate. Each label receives at least five points on each of five edges, so Q(K) is at least 30N. When many weights are at least 24 this can improve on 240E alone.

# 16   Sharing a pentagon across components

On a pentagon let f count fixed points, b the labels in transpositions and l the labels in longer orbits. They sum to 55. Long orbits cannot use light edges, so each of their labels earns at most 30.

```
41b + 30l = 2,255 − 41f − 11l ≤ 2,222 − 8f
```

If f vanishes, even b forces l at least three. Otherwise one fixed point already covers the required saving. Equality is possible arithmetically only for the following allocations.

```
(f,b,l) = (0,52,3)    or    (1,54,0)
```

There are h pentagons in G. Each Petersen edge lies on four pentagons of the copy, so each copy supplies twelve fixed records and fifteen support edges. Let t(e) count components using e, including closed components.

```
h = 92,625 × 56² / 5 = 58,094,400       I = Σ_e t(e)
240(I − 15P) ≤ Σ_open Q(K) ≤ 2,222 h − 96P
240 I ≤ 129,085,756,800 + 3,504 P
```

If P vanishes, the mean number of components using an edge is at most 435,512 / 75, about 5,806.827. The pointwise bound of Study 873 remains available for the maximum.

# 17   How large can one open component be?

Set aside one open component of order M with e support edges. The others have T − 10P − M open states and I − 15P − e support edges counted with component multiplicity. Apply Section 15 to the others to obtain

```
200I + 41M ≤ 41T + 200e + 2,590P.
```

In the score budget of Section 16 reserve 30M for the chosen component. Each remaining open support edge still costs at least 240. With e at most 92,625 the two bounds read

```
200I + 41M ≤ 109,187,585,000 + 2,590P
240I + 30M ≤ 129,107,986,800 + 3,504P.
```

For P zero take the minimum of both bounds and T and round down to a multiple of ten. The first row still permits a single component to contain all states. The last row is a numerical implication at the threshold only.

```
I                    M at most
92,625               2,662,660,000
500,000,000            224,087,430
537,857,320                741,000
```

For a collection one may take M to be the sum of orders, keeping the terms 200e and 240e with e summed over the components. The edge count of the union cannot replace this multiplicity.

# 18   Antipodes on twelve-cycles

Return to the 21 points of Section 9. Each of sixteen children has three far partners, giving 24 far pairs. The twelve avoiding A form one cycle. Each step follows B,C,D and subtracts one. Six steps preserve the branch and add two.

```
Bᵢ — Cᵢ₋₁ — Dᵢ₋₂ — Bᵢ₋₃ — …
```

Each far pair has its own meeting t. For each avoided branch A one more flip gives z(A,t) = μ(A,t). By Section 9 consecutive pairs require different z. If there are only two, they alternate and opposite positions receive equal z.

Exactly four far pairs avoid any given two branches. Shifting the original labels by two gives antipodes in both cycles since rebasing only translates and reverses coordinates. If both branches used just two z, two opposite t would share two neighbours. The two z must differ, or the branches and x give a quadrangle.

At most one branch uses only two z, so at least eleven new points are required in total.

# 19   A degree-four point or a twelve

Both starting conditions give the 21 points of Section 8. All 24 meetings t of Section 9 belong to the support and each contacts exactly two original children. A z meets a branch touched by neither old contact of its t. Thus z is outside both the original structure and the set of 24 meetings.

```
s ≥ 21 + 24 + 11 = 56
```

Each child gains three neighbours and each branch at least two. The twenty noncentral points of the original structure therefore have degree at least seven. Suppose l meetings have degree four. Each such t meets two distinct z.

Section 12 of Study 873 gives at least six for a neighbour of a degree-four point. Here we have at least seven. Any degree-four point itself forces a 21-point structure. Its four branches each gain at least two neighbours by Section 18 and hence reach seven. This expansion is independent of the degree sum below.

Each relevant z of degree d at least seven meets at most d−1 of these t and d−1 ≤ 2(d−4). Their total excess over four is at least l. Each remaining t contributes at least one. Use Section 15 and divisibility by ten.

```
2E ≥ 4s + 60 + (24−l) + l ≥ 308
E ≥ 154       41N ≥ 30,800       N ≥ 760
```

# 20   Mean weight for the remaining components

Assume minimum degree at least five with no twelves. Let L,J count edges of weights 15 and 18. At each long end mark the 2k units of the two original claws on each of the three neighbouring edges of Section 11. A unit is a position in a claw orbit at that endpoint.

At one end of a receiving edge a unit cannot be marked from two sources. They would belong to the same claw, but the first source forces both other edges in that claw to weigh at least 24. The two ends may count separately.

Let the g receiving edges have mass m. The r edges that are neither sources nor receivers have mass q. For total weight W we have

```
30L + 36J ≤ 2m       24g ≤ m       20r ≤ q
W = 15L + 18J + m + q = 3N
```

Three quarters of m cover 18g and the remaining quarter covers at least 3L. If L vanishes, five sixths cover 20g and the other sixth covers at least 2J. Therefore

```
W ≥ 18E       L = 0  ⇒  W ≥ 20E.
```

# 21   Small supports and the order bound

Let a count degree-five points. By Section 13 all their neighbours have degree at least seven. Use d ≤ 7(d−6) on these neighbours to get

```
5a ≤ E       5a ≤ 7(2E − 6s + a)       35s ≤ 12E.
```

If L is positive, Section 12 gives s at least 43, E at least 126 and N at least 756. If L vanishes and s is at least 39, E is at least 114 and N at least 760.

For s at most 38, neighbour degrees sum to at most s−1 by girth. Maximum degree is at most seven and every degree-seven point has at least five degree-five neighbours. If a five exists, expanding two layers from it gives at least 1 + 5 × 4 fives. Expanding from an adjacent seven gives at least 1 + 5 × 4 sevens. Their sum exceeds 38.

Thus minimum degree is at least six and s at least 37. Equality forces six-regularity and a unique meeting for every nonedge. The adjacency matrix satisfies the identity below with J all ones. On the orthogonal complement of the constants the conjugate roots have equal multiplicities by rationality. The trace would be 6−18, contradicting the zero diagonal.

```
A² + A = 5 Id + J       λ = (−1 ± √21) / 2
```

At s = 38 there are at least 114 edges. Combine with Section 19 and round up to a multiple of ten.

```
N ≥ 760       T ≥ 10P + 760(c−P)
```

# 22   Independent calculations

The script check.py separates periods five and six, using six oriented light types and two heavy types. Of eight to the fifth power ordered words, 1,202 pass. The maximum score is 41, attained by twenty words with two twelves and ten with three. These words have not been shown to occur together in a host.

The script examples.py starts with the partial graphs of Section 8. It flips only when a meeting is present and records pairs where it is missing. For period four these are exactly the far pairs. It checks antipodes on all four twelve-cycles and for period five checks the fifteen required pairs and fifteen chords.

```
k      vertices      states reached      missing pairs
4         21                72                 24
5         25                60                 30
6         29                72                 36
```

Using the degree-seven construction in Study 870 gives 1,260 pentagons and 31,500 fixed corner records. For nonfixed tests we build partial pentagon matchings with periods two, three and four, making ninety checks over both orientations.

# 23   Scope of formal verification

P874.lean imports only Std under Lean 4.19.0. The log reports foundational dependencies for all 39 theorems. The audit allows only propositional extensionality, choice and quotient soundness and checks for proof gaps.

Geometry.cornerRotation verifies the incidence equivalence of Section 5. The lemma rotate proves return equivalence under a change of start. Ring15 separates all meetings, distinguishes adjacent branches and forces a third branch under explicit incidence assumptions. The lemma noTwoSmall carries two alternating assignments to a quadrangle contradiction.

Five.pentagon checks cyclic words over six types by kernel reduction. Five.joint and Five.localSum prove the joint and local bounds on supplied records. The theorem componentFloor combines two cases to get 760. The theorem allComponents sums component orders and largest proves both concentration bounds.

Constructing the records, proving score allocation, geometric classification and subtraction, support expansion, nonduplication of marks and the spectral exclusion of order 37 are paper arguments. Their inputs are explicit hypotheses in the code. An end-to-end formalization from the Moore axioms remains open.

# 24   Conclusions and the missing constraint

Rearrange Sections 16 and 21 as a lower bound on copies. Take the maximum and round upward. The first statistic c counts components and I counts support edges with component multiplicity. Both bounds hold on the same host.

```
P ≥ max(0, (760c − 2,662,660,000) / 750,
             (240I − 129,085,756,800) / 3,504)
```

For P zero, Study 873 allowed 4,437,766 components. The present cap is 3,503,500. The old pointwise cap of 6,951 still applies alongside the new mean cap of 5,806 and 62/75. A mean bound alone does not control a specified edge.

What is missing is control of repeated appearances of one component across pentagons. In the single three-cycle case of Section 16 one can ask whether propagation across adjacent bases forces labels into larger groups of the same colour and lowers the score. We have neither forced positive P nor inferred existence of G.

## Inputs from this series

The small graph code of Study 870. The state and orbit model in Study 872, Sections 2–4 and 10–13. Grids, table classification and support structure in Study 873, Sections 3–15. See repository directories studies/870, studies/872 and studies/873.
