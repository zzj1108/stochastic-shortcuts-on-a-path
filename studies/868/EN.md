# Four-cycle transfers across claws and fourth branches

*Blocking at a neighbour, a congruence and twelve local models*

Zijia Zhang  ·  2026-12-31  ·  Working paper, not peer reviewed

Research, writing and formalization assisted by ChatGPT.

Assume a simple strongly regular graph with parameters (3250,57,0,1). We ask whether the transfers of Study 867 can close around several orbits. Four-cycles refer to the row permutation. The host contains no quadrangles.

A transfer between two four-cycles forces two four-cycles at each of three neighbouring centres. None of their starts completes the prescribed first two steps. Each output has at most two origins. Across all claws, at most one quarter of the four-cycles can transfer fully to four-cycles.

## Minimum number of fourth branches

Retain the forced triples and require that a branch never repeat a label within a coordinate. The minimum is six at lengths 4, 6, 8 and 12, and seven at all other possible lengths.

Every length admits a Petersen-free local construction. Completion to a Moore graph remains open.

# 1  The question and three levels

Let P count Petersen copies by vertex set. A transposition at a claw gives an explicit copy. Excluding P=0 requires ruling out simultaneous avoidance of transpositions at every claw.

At the host level, distinct nonadjacent vertices have a unique common neighbour μ and adjacent vertices have none. Changing centres keeps the same physical vertices.

At the second level, keep the triples forced by a ring and assign a fourth branch to each witness. Witnesses assigned to the same branch face simultaneous restrictions in three coordinates.

At the third level realize the assignments as partial graphs and check degrees, short cycles and Petersen copies. Some distinct nonadjacent pairs in those graphs still lack common neighbours.

The lower bounds on branch counts hold in the host. The constructions attaining them cover the last two levels only.

# 2  Three matchings at a claw

Fix distinct neighbours i,u,v of x. Begin with labels on the i branch. Write sa for s(a).

```
T = N(i) ∖ {x},      card(T)=56.
C_a=a,       B_a=μ(u,a),        A_a=μ(v,a).
```

The branches are disjoint. A point on one branch misses the parent of any other. Their unique common neighbour gives the perfect matching between branches.

```
A_a ∼ C_a,      B_a ∼ C_a,      A_a ∼ B_sa,       j=s⁻¹.
```

Fixed points give triangles. If sk=t and st=k, root at i with neighbours x,k,t. Their six children form this hexagon with siblings opposite one another.

```
u — B_k — A_t — v — A_k — B_t — u.
```

These ten distinct vertices and fifteen edges form a Petersen graph. Every other pair already has a common neighbour within it, precluding extra edges.

# 3  Triples and the six steps

Write E(a,b,c) if some d meets A_a, B_b and C_c. Any two coordinates determine the third. The matchings and common-neighbour axiom give

```
∃c E(a,b,c)   ⇔   a≠b, sa≠b.
∃b E(a,b,c)   ⇔   a≠c, sa≠c.
∃a E(a,b,c)   ⇔   b≠c, sc≠b.
```

For example, given a,b passing the first test, take d=μ(A_a,B_b) and then c=μ(i,d). There are 3024 entries. Each of the following moves requires its image to be present.

```
L(a,b,c)=(jb,sa,c),   H(a,b,c)=(a,c,b),   V(a,b,c)=(c,b,a).
```

When s²z≠z there is a unique k=h_z with E(k,z,sz). Walk L,H,V,L,H,V from this entry with p=jz and t=sz.

```
(k,z,t), (p,sk,t), (p,t,sk), (sk,t,p),
(z,s²k,p), (z,p,s²k), (s²k,p,z).
```

The last entry gives h_p=s²k.

# 4  Transfers and consistent phases

If all four starts of a length-four orbit C finish the walk, s⁸k=k. The source k lies outside C. The projections exclude z, sz, jz, and k=s²z would equate the first and last coordinates of the final entry. The target period is 2, 4 or 8.

Here C→D means that the target also has length four. Each C has at most one target. Section 13 of Study 867 excludes D→C. A directed ring of distinct orbits has length m satisfying

```
3 ≤ m ≤ 14.
```

Choose temporary origins and number along s modulo four. Moving an origin to e requires the next origin to move to the old phase of h_e, namely α−2e, where α was the source phase at the old origin.

Two such changes have slope four, zero modulo four. One trip around the ring is constant and has a unique fixed point. Thus all origins can point to the next origins simultaneously.

# 5  The 24 entries of a transfer

Label the source 0 to 3 and the target 4 to 7 in order with k=h₀=4. The sources are 4,6,4,6. Each path ends at another start, giving the following 24 distinct triples, grouped by first coordinate.

```
(0,2,7)   (0,3,6)   (0,6,3)   (0,7,2)
(1,0,4)   (1,3,5)   (1,4,0)   (1,5,3)
(2,0,7)   (2,1,6)   (2,6,1)   (2,7,0)
(3,1,5)   (3,2,4)   (3,4,2)   (3,5,1)
(4,0,1)   (4,2,3)
(5,1,3)   (5,3,1)
(6,1,2)   (6,3,0)
(7,0,2)   (7,2,0)
```

Each entry has two source labels and one target label. Writing φ for the phase within an orbit, direct substitution gives

```
φ(a)+φ(b)+φ(c) ≡ 1  (mod 4).                           (1)
```

Distinct transfers cannot share an entry. The orbit occurring twice identifies the source.

# 6  Diagonals and two extra records

Call a triple symmetric if its three distinct labels occur in all six orders. Section 5 forces two such sets.

```
{0,2,7},          {1,3,5}.
```

Each gives three H anchor edges. The remaining label of the set supplies the source for each edge. Four further H edges occur.

```
{0,4},    {2,4},    {1,6},    {3,6}.
```

There are ten in all. Section 15 of Study 867 used the eight edges between orbits. The extra two are the source diagonals {0,2} and {1,3}, obtained by pairing across paths.

## Independence of the origin

For start a and k=h_a the two symmetric sets are

```
{a,s²a,jk},          {ja,sa,sk}.
```

These follow directly from the paths at ja and sa.

# 7  A four-cycle at a neighbouring centre

Theorem 1. A symmetric set {a,b,c} forces a four-cycle at centre i, root a, with the other branches b,c. Write d with three indices for a witness.

```
r=B_a,      t=d_bca,      w=A_a,      z=d_cba.
```

All four lie on the a branch. Each projection to the b and c branches follows from two known edges and uniqueness.

```
                 r             t              w             z
b             d_cab         A_b         d_acb          B_b
c             d_bac         B_c         d_abc          A_c
```

Follow the matching from c to b to read the new permutation σ. Adjacency of d_bac and A_b gives σr=t. The other steps use B_c with d_acb, d_abc with B_b, and A_c with d_cab.

```
r → t → w → z → r.
```

Since r≠w, the least period is four.

# 8  Why the first two steps fail

Write E′ for the new table. The old u meets B_c,B_b,B_a and v meets A_c,A_b,A_a. The projections in Section 7 give

```
E′(t,z,r),            E′(z,t,w).                          (2)
```

Suppose one can start at E′(k,r,t) and take L then H. The second step gives E′(z,t,σk). Comparing with (2) yields σk=w and k=t, contradicting distinct first and last coordinates.

At t the initial triple must be E′(z,t,w). Its first L move would require E′(r,r,w), again impossible. Exchange r with w and t with z to cover the other two starts.

Thus no start on this orbit completes LH. Adding further table entries cannot remove the obstruction.

# 9  The pattern left by a ring

Write (r,h) for phase h of orbit r, taking the first index modulo m. At the neighbouring centre i each transfer gives two different claws with leaf sets

```
X_r = {(r,0),(r,2),(r+1,3)}
Y_r = {(r,1),(r,3),(r+1,1)}.
```

The two sets of a layer are disjoint. Both X_r and Y_r share one leaf with Y in the next layer. Comparing phases excludes other intersections. Even at m=3 a pair of layers is joined by just one directed transfer.

Join sets that share a leaf, ignoring i. The m sets Y form a ring with one X attached at each Y. The figure shows m=4. Each node carries a blocked four-cycle as in Section 8.

# 10  Why an output has at most two origins

Fix an output claw with unordered leaves and one four-cycle. Choose an order a,b,c. The branch matchings expand the four-cycle to a twelve-cycle with every third point on the same branch.

In Section 7 the six original A and B points alternate with six witnesses around the twelve-cycle. Choosing one alternating class fixes antipodal points r,w on the a branch.

For a valid origin put t=σr and z=σw. Write W′ for projection to c. Necessarily

```
u=μ(r,W′_t),      v=μ(w,W′_z),      x=μ(u,v).
```

Exchanging r,w exchanges u,v. The unordered original claw is determined. Among the old rows a,b,c, two lie on the source orbit and one on the target. The orbit covering two rows and its target are unique.

There are two alternating classes. Each output therefore has at most two origins.

# 11  A global quarter bound

Count an unordered claw together with one twelve-cycle of its branch matchings as one object. Let M count all objects, F those transferring fully to another four-cycle and B the distinct outputs from Sections 7–8.

Check invariance under reading order. Interchanging A and B inverts s. Under cyclic rerooting one can keep the labels by transporting the entries as follows.

```
(a,b,c) ↦ (c,sa,b).
```

In Section 5 cyclic rerooting replaces the target origin k by sk. Swapping A and B reverses the numbering and changes the origin to s²k. These operations generate all orders and preserve both twelve-cycles.

Each transfer gives two outputs at each of three distinct neighbouring centres. Section 10 bounds multiplicity. Section 8 prevents an output from transferring. Hence

```
6F ≤ 2B,       F+B ≤ M,        4F ≤ M.                  (3)
```

This bounds the sum over all claws. An individual claw need not obey the same ratio.

# 12  Allocation on a common base edge

Fix i,x,u and vary v over the remaining 55 choices. For each unordered pair {a,b} take the neighbour of B_a in row b and that of B_b in row a. Any H pair must use these two witnesses.

If the common neighbour is the source A_k, it fixes v=μ(x,A_k). For a transposition the common neighbour is v itself. Different choices cannot take the same pair.

Each transfer to a four-cycle takes ten pairs. Eight cross the orbits and two are internal diagonals. Reusing a crossing edge would require the same two orbits. Study 867 rules out the reverse direction.

Let R count all transfers to four-cycles in the 55 tables, and J the transpositions in the same family. Then

```
10R+J ≤ 1540,                   R ≤ 154.                   (4)
```

R counts only targets of period four. The earlier bound of 192 also included targets of periods two and eight.

# 13  A branch must match three coordinates

For each triple witness d put D=μ(x,d). Since d meets A_a, B_b and C_c, it is neither x nor adjacent to x, and D cannot be one of the three original parents. There are 54 candidates.

Two entries assigned to D with the same first coordinate give two common neighbours of D and A_a. They coincide, and their projections determine the same entry. The other coordinates work identically.

Use D as a colour. A ring of length m gives 24m entries on 4m labels per coordinate. A colour cannot reuse a label within any coordinate, so

```
load(D) ≤ 4m,           number of colours ≥ 6.
```

With only six colours, each colour must exhaust every label in each coordinate. A label may be reused in a different coordinate.

# 14  Strict loss at odd lengths

Theorem 2. On a ring of odd length a fourth branch carries at most 4m−1 entries. At least seven fourth branches are required.

Suppose a branch carries 4m entries. Sum phases one coordinate at a time. Each coordinate uses m copies of 0,1,2,3. The total over three coordinates is

```
3m(0+1+2+3) = 18m ≡ 2  (mod 4).
```

On summing by triples, (1) contributes one per entry, giving residue 4m. This contradicts the preceding calculation. Six such branches cannot hold all 24m entries.

## The shortest ring

Three four-cycles give 72 entries and at most 11 per colour. The construction in Section 19 uses seven colours with loads

```
10, 9, 11, 11, 10, 10, 11.
```

The odd-length bound is attained in this model.

# 15  Balance with six colours

Consider an assignment with six colours. Call the 24 forced entries of one transfer a block. For a fixed colour let n_r be its number of appearances in block r.

Each entry uses two labels of its own orbit and one of its successor. All four labels of each orbit must appear once in every coordinate. Thus

```
n_{r−1} + 2n_r = 12.
```

Subtract the constant solution 4. Going around the ring multiplies the deviation by the m-th power of −2, so it vanishes. Each colour occurs exactly four times per block.

## Joining one colour

Use twelve bits for four phases in each of three coordinates. Four entries use eight current bits, leaving four bits I, and occupy four next bits O. The previous O must equal the present I.

Discard any set of four that repeats a label within a coordinate.

# 16  Reducing to 66 states

Enumerate all four-element subsets of the 24 entries in Section 5. Each valid choice defines I→O. A colour on a ring follows a closed walk, so delete arrows without a return path from O to I.

```
10626  →  828  →  432.
```

Partition the 24 entries into six retained choices. Select the first uncovered entry and try all compatible choices containing it. Each unordered partition is generated exactly once.

The input state is the sorted list of six I masks. The output uses the six O masks. Repeated deletion of states with no predecessor or successor preserves all closed walks.

```
109980 partitions,       109033 ordered state pairs.
66 states,     80 ordered state pairs,     84 transitions.
```

Each surviving state has six distinct masks. Keep parallel transitions because they may transport colours differently.

# 17  Preserving the identities of colours

Each surviving partition defines a permutation π on six positions. In increasing output-mask order list the corresponding input indices. This permutes the ordered list of colour names into the next list.

A closed ring must return every colour to its own position. The product is the identity, so the sum of inversion parities ε is even. Returning only to the unlabelled state can give false positives.

## A short certificate

Give each state three integers (r,b,t). The endpoints of an edge share r and b, with

```
r ∈ {4,6},      b ∈ {0,r/2},
t_next ≡ t + 1 + b ε   (mod r).                         (5)
```

The classes (4,0), (4,2), (6,0) and (6,3) have 10, 12, 18 and 26 states. Lean checks all 84 edges. Python independently rebuilds the edge list from the 24 entries.

# 18  The exact six versus seven distinction

Sum (5) around the ring. Consecutive t values cancel. The term with b vanishes because the sum of the parities is even. Hence

```
m ≡ 0  (mod r),            r=4 or r=6.
```

This excludes odd lengths as well as 10 and 14. The last two pass the single-colour congruence of Section 14 but cannot close with six colours.

Theorem 3. For 3≤m≤14 the minimum number of branches in the forced-entry assignment problem is as follows. The lower bound uses the exhaustive step in Section 16. Section 19 supplies the upper bound.

```
6         m ∈ {4,6,8,12}
7         m ∈ {3,5,7,9,10,11,13,14}.
```

In a host, any ring using just six fourth branches must have a length from the first line. The host may impose further costs.

# 19  Constructions for every length

Assign a colour to each entry in the row order of Section 5. A length m uses 24m digits. For length three the following lines give the three blocks.

```
146365422536301413162002
046232545643513625300162
064315464562035402311025
```

The complete data are in examples in P868.lean. Each example gives the length, colour count and a single integer. Read three bits per entry from the low end, with colours indexed from zero.

The kernel gives one bit to each coordinate, actual label and colour. A used bit cannot be reused. Check each block with its successor, including the last with the first.

Nonconsecutive blocks share no orbit. Python also checks three sets per colour on the whole ring. For every odd length some colour occurs exactly 4m−1 times.

# 20  What the partial graphs contain

Take x and parents v,u,i. Put 4m points on each branch and add the three matchings of Section 2. For each colour add a parent adjacent to x. For each forced entry (a,b,c) add a vertex d with neighbours

```
A_a,          B_b,          C_c,          D_colour.
```

Add no further edges. For q fourth branches the order is 4+36m+q. The checker verifies maximum degree at most 57, absence of triangles and quadrangles, and recovers the orbit and both witnesses at every new claw in all six leaf orders.

## Checking for Petersen copies

Enumerate each root, three neighbours and two children of the first neighbour. In a copy the four other children are determined by unique common neighbours. Two cross edges remain to test. The search finds no copies in the twelve graphs.

The length-three graph has 119 vertices and 370 edges. The length-fourteen graph has 515 vertices and 1690 edges. Further matchings and common neighbours required by the host are missing.

# 21  Completing every selected branch matching

A stronger test keeps x and b branches, each with a parent and 56 children. Every pair of branches receives a perfect matching of their children. Each entry in Section 5 must retain a witness of the assigned colour.

```
b = 9       m = 4, 6, 8
b = 10     m = 3, 5, 7, 9, 10, 11, 12, 13, 14.
```

Start with the initial three matchings and required witnesses. When extending a pair, discard edges closing triangles or quadrangles and avoid transpositions relative to existing two-step matchings. Store the final permutations and independently check edges and Petersen patterns.

None of the twelve results contains a triangle, quadrangle or Petersen copy. Length twelve uses seven fourth branches and length thirteen uses a different assignment. Necessity of seven in the extension at length twelve is unproved.

For length fourteen the graph has 571 vertices. Ten parents have degree 57. The root and 560 children have degree 10. The remaining 47 branches still have to be added simultaneously.

# 22  A new sufficient condition for a copy

Corollary. Suppose all four six-step paths on C exist and k is the source at a. Assume k is outside an eight-cycle and the following configuration is absent at centre i. Then k is in a transposition.

At the claw with leaves a, s²a, jk there is a four-cycle with opposite positions witnessed as in (2) by u,v sharing the original x. None of its four starts completes LH.

Section 4 leaves periods 2, 4 and 8. Period four produces exactly this configuration by Sections 6–8. Only two remains, giving ten vertices by Section 2.

A stronger but simpler hypothesis is that every four-cycle at the neighbouring centre has at least one start completing LH. This too excludes the configuration.

# 23  What is missing for positivity

Let Z count unordered claws for which some order passes the corollary in Section 22. Each copy contributes at most ten of them. Thus

```
P ≥ ⌈ Z / 10 ⌉.
```

Positivity of Z is unproved. Equation (3) caps the global fraction of transfers to four-cycles. Equation (4) caps their use of pairs after fixing a base edge and first branch. Both allow zero transfers.

## A further completion test

Each old parent in Section 21 already has full degree. To add a branch, each of its 56 children must choose one neighbour on each old branch, bijectively on each.

Old points chosen by one new child must neither be adjacent nor already share a neighbour, by exclusion of triangles and quadrangles. Even when one branch is feasible, different new branches cannot reuse a pair of old points.

A further test is to allocate these pairs across all remaining branches jointly. Excluding a particular matching table would not exclude all constructions of its ring length.

# 24  Scope of verification and references

P868.lean constructs the permutation and triples from host axioms. Flag.emit and Table.noTwo verify the blocked orbits. Flag.localCopy gives the conditional copy. Flag.oddLoad uses coordinate uniqueness at a common branch and the stated phase and roster conditions.

Lean checks the twelve assignments, the congruences on 84 edges and the period conclusion given even sign sum. The exhaustive reduction to 66 states is recomputed by check.py. Global counting, the sign product and the interpretation of local constructions are manuscript arguments.

The formalization does not cover every step from the host to all numerical bounds. The verification guide specifies theorem inputs and scope.

## Earlier studies

Study 865, Section 19 gives fixed-branch allocation. Study 867, Sections 8–17 prove propagation, nonreturn and the preceding bounds.

```
studies/865/EN.md        studies/867/EN.md
Git 55ae9e51b0f193db829d0e34a1dc671a17ec1bbd
```
