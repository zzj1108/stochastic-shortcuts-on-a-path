# Vertex deletion and the spread of local changes

*Degree 57 Moore graphs · A sharp extension threshold*

Zijia Zhang  ·  2027-01-01  ·  Working paper, not peer reviewed

Research, writing and formalization assisted by ChatGPT.

In hypothetical degree 57 Moore graphs of diameter two, every prescribed isomorphism between induced subgraphs obtained by deleting at most 111 vertices extends uniquely to the full graphs. At 112 deletions a prescribed correspondence may fail to extend even for isomorphic hosts.

The threshold constrains the removal of Petersen copies by local changes. Compare two labelled full graphs. If the open neighbourhoods of at most 740 vertices differ, an isomorphism fixes all vertices whose neighbourhoods agree and moves at most 111 vertices.

In twelve examples from Study 870 a local change involves two or three rows in one matching. If both versions admit full extensions, then after aligning root and branch coordinates at least 324 or 356 exterior vertices must also change neighbourhoods.

These comparisons require no known instance. They leave open whether the number of copies must be positive.

# 1  Four conclusions and their scope

A full graph is simple and undirected with parameters (3250,57,0,1). Every degree is 57. Adjacent vertices have no common neighbour and distinct nonadjacent vertices have exactly one. All neighbourhoods are open.

Theorem 1. At most 111 deletions allow unique extension of every given residual isomorphism. If a full graph exists, 112 is the first possible failure.

Theorem 2. Label the two graphs on the same set. If both endpoints of every changed edge belong to a set S of size at most 740, there is an isomorphism moving at most 111 vertices, all within S.

Theorem 3. Fix the root and all parent relations. If a region of k specified branches goes from containing a Petersen copy to containing none, at least 741 neighbourhoods change in at least 30 branches. At least 708−32k changes occur outside the region.

Corollary. Section 17 gives the exterior bounds for the twelve examples. Only the threshold in Theorem 1 is claimed sharp.

# 2  From a correspondence to one more vertex

Use the prescribed isomorphism to identify retained vertices. Label the equally many missing vertices by any bijection. We obtain G,H on one vertex set. Let T be the missing set and Q its complement. The graphs agree on the induced subgraph on Q.

For a missing vertex u let X be its neighbours in Q. If a missing vertex v of H has exactly X as neighbours in Q, match u to v. Swap two missing labels in H if necessary and add the matched vertex to the known part.

It suffices to find such a pair for every nonempty T of size at most 111. Suppose no such pair exists. Among missing vertices on both sides select one of minimum internal degree. Exchange the names of the graphs so this vertex u is in G.

```
h = size(T) ,     d(v) = size(N_G(v) ∩ T) .
δ = d(u) ,       X = N_G(u) ∩ Q ,        k = 57−δ .
```

At each retained vertex the number of missing neighbours is the same on both sides because its known degree is the same.

# 3  Counting around a missing vertex

Take any missing vertex u. Each other vertex either meets u or lies at the end of a unique two-step path from u. Every neighbour counts u itself once. Hence

```
Σ_{x∈N_G(u)} d(x) = 57 + h − 1 − d(u) .
```

Lean needs only the upper bound. The sets of missing neighbours of these neighbours, with u removed, are disjoint and avoid u and its neighbourhood. This uses only absence of triangles and quadrangles.

For the u chosen in Section 2 each of its δ missing neighbours has internal degree at least δ. Write W for the sum of missing degrees over its retained neighbours. This gives

```
δ² + W + δ ≤ h + 56 ≤ 167 .
δ ≤ 12 ,       k ≥ 45 ,       W ≤ 167 .
```

We will use both upper and lower bounds on W. Taking the minimum over both graphs ensures that no candidate neighbourhood on the other side can be larger.

# 4  How retained pairs constrain the other graph

For every missing vertex v of H form a subset L(v) of X. For x in X let t(x) be the number of its missing neighbours in H. By Section 2, t(x)=d(x).

```
L(v) = N_H(v) ∩ X .
```

Any two distinct members of X are nonadjacent in G and have u as their unique common neighbour. Since all edges within Q agree, the pair is nonadjacent in H and has no common neighbour in Q. Exactly one L(v) therefore contains both.

No L(v) equals X. Otherwise v has the maximum possible k neighbours in Q and matches u. Pair coverage now implies that each x occurs at least twice, so t(x)≥2.

# 5  A large set and its exterior points

If every t(x) were at least four, W would be at least 180, contradicting Section 3. Thus some x has t(x)≤3. If all sets through this point had size at most three, they could not cover the other 44 or more points.

Choose L(v) of size m at least four and put s=k−m. Section 4 gives s≥1. Each exterior point z in X must pair with the m points of L(v). In H these pairs require m distinct missing vertices. Otherwise two points in L(v) would have two common neighbours.

```
t(z) ≥ m ,       W ≥ 2m + ms .
```

Each missing vertex shown next to z can reach only one point in the displayed set.

# 6  Where 111 enters

Rewrite the product bound from Section 5 with a linear term and an explicit remainder.

```
2m + ms = 3k + s − 4 + (m−4)(s−1) ≥ 3k−3 .
h ≥ δ² + δ + 3(57−δ) − 3 − 56
  = 111 + (δ−1)² .
```

Since h≤111, equality is necessary throughout. In particular δ=1, k=56, s=1, m=55 and W=165. The unique missing neighbour also has internal degree one.

The sole exterior point has t(z)≥55. The other 55 points each contribute at least two. The total 165 forces t(z)=55 and all other contributions to equal two.

The argument applies to every missing vertex of internal degree one in G. Each such vertex meets another vertex of internal degree one and has a retained neighbour incident with exactly 55 missing vertices.

# 7  Two retained vertices nearly cover T

Take adjacent missing vertices u and v of internal degree one. By Section 6 they have retained neighbours x and y respectively, each with 55 missing neighbours. Absence of triangles ensures x≠y. Put

```
A = N_G(x) ∩ T ,     B = N_G(y) ∩ T ,
E = T ∖ (A ∪ B) .
```

Without quadrangles the intersection has size at most one. If the sets are disjoint E has one point. If they intersect E has two.

Any other retained vertex has at most one neighbour in each of A and B and at most two in E, hence at most four in T. Thus only x and y can have 55 missing neighbours.

Section 6 puts every vertex of internal degree one in A or B, adjacent within T only to another such vertex. Every point of E thus has internal degree at least two. This remains true at every vertex reached along edges in T starting in E.

# 8  Ruling out disjoint sets

Suppose A and B are disjoint. Let a be the only vertex of E. Section 7 gives a three-step walk in T from a, with no immediate reversal. Absence of triangles makes the four vertices distinct.

```
a → b → c → f .
```

Each of the last three points belongs to A or B. Two points in the same set cannot be adjacent since they would form a triangle with x or y. The memberships of b,c,f must therefore alternate. In particular b and f lie in the same set.

Now b and f have two common neighbours. One is the missing vertex c and the other is the retained vertex x or y. This is impossible.

The figure takes b and f in A. Dashed edges are forced by their membership.

# 9  Ruling out one common point

Let r be the common missing vertex of A and B. It has a missing neighbour a. Any such neighbour lies outside both A and B since otherwise it would close a triangle. Thus a lies in E.

Both a and r have internal degree at least two by Section 7. Choose a neighbour b of r other than a, and a neighbour c of a other than r, all in T. Then b also belongs to E.

If c belongs to A then x and a have both r and c as common neighbours. Membership in B gives the same contradiction with y. Thus c belongs to E. Since E contains only a and b, this forces c=b, closing the triangle on r,a,b.

Both cases are impossible. A missing pair can always be matched, and iteration of Section 2 produces the extension.

# 10  Uniqueness and the 112-vertex obstruction

Suppose two isomorphisms disagree precisely on a nonempty set M of at most 114 vertices. Take u of minimum internal degree d in M. Section 3 gives

```
d² + d ≤ 114 + 56 = 170 .
```

Thus u has at least two neighbours outside M. Their images agree under both maps and have a unique common neighbour, forcing the two images of u to agree. The extension of Section 2 is therefore unique.

Now take an edge xy in any full graph. Delete all neighbours of its endpoints other than each other. The two sets have 56 vertices each and are disjoint. The edge xy becomes isolated. Swapping x and y alone and fixing the other retained vertices is a residual isomorphism.

An extension would differ from the identity only on those 112 points and x,y, contradicting uniqueness just proved. The obstruction concerns the prescribed pairing. The two hosts can even be the same graph.

# 11  What a changed edge forces

Compare full graphs G,H on the same labels. Let S contain every vertex with a different neighbourhood. Each row of the adjacency matrix outside S agrees, so every vertex has the same number a(x) of neighbours in S on both sides.

Suppose xy is an edge lost from G. For each neighbour z of x outside S, the pair y,z was nonadjacent with common neighbour x. It remains nonadjacent in H. Its new common neighbour t must lie in S. Otherwise it would also be an old common neighbour and it cannot be x.

Distinct z require distinct t, since otherwise x and t have two common neighbours in H. Thus 57−a(x)≤a(y). Interchange G,H for a gained edge.

```
a(x) + a(y) ≥ 57 .
```

# 12  Reducing neighbourhood changes to deletion

Mark those vertices in S that have at least 29 neighbours in S and denote their set by L. Section 11 shows that every changed edge has an endpoint in L.

```
L = {x ∈ S  satisfying  a(x) ≥ 29} .
```

After deleting L the induced subgraphs agree label for label. If L has at most 111 vertices, Theorem 1 extends the identity on the remaining vertices. Only points in L can move under this full isomorphism.

Consequently, if no isomorphism fixes every point outside S, then L has at least 112 members. Take any 112 of them as D. Every member of D has at least 29 neighbours in S, giving at least 3248 incidences.

We do not assume the full graphs are nonisomorphic. Even isomorphic unlabelled graphs can trigger the bound if their specified regional labels cannot be fixed.

# 13  A second moment forces 741 vertices

Let m(x) count neighbours of x in D. The first identity counts degrees of points in D. The second uses at most one common neighbour per ordered pair of distinct points in D.

```
Σ m = 57 × 112 = 6384 .
Σ m² ≤ 6384 + 112 × 111 = 18816 .
Σ_{x∈S} m(x) ≥ 29 × 112 = 3248 .
```

For nonnegative integers j,m there is no integer strictly between j and j+1, giving

```
(m−j)(m−j−1) ≥ 0 .
(2j+1)m ≤ m² + j(j+1) .
```

Take j=4 inside S and j=1 outside. Sum over all points, writing n for the size of S.

```
3 × 6384 + 6 × 3248 ≤ 18816 + 2 × 3250 + 18n .
18n ≥ 13324 ,       n ≥ 741 .
```

For n≤740 the isomorphism in Section 12 therefore fixes the entire complement of S. This proves Theorem 2.

# 14  Petersen copies in specified branches

At root o call its 57 neighbours parents and each parent's 56 other neighbours children. The girth and diameter conditions partition the remaining vertices into these branches. The unique common neighbour of a child and another parent gives its match in that branch.

Align the root, parents and child sets of corresponding branches. Take S to consist exactly of vertices with differing neighbourhoods. It consists of children only. Choose a set B of k parents. Region R consists of the root, B and all their children.

Suppose R contains a Petersen copy in G and none in H. An isomorphism fixing the complement of S fixes the root and each parent in B. It must carry R onto itself and transport the copy into R in H, a contradiction.

Thus D from Section 12 exists and S has at least 741 members. The argument compares occurrence inside R only and permits other copies elsewhere.

# 15  How many changes must lie outside

Let F consist of the members of S outside R and let n be its size. Every point of D is a child. Under each selected parent in R it meets at most one child. Otherwise that parent and the point would have two common neighbours.

Hence each point of D has at least 29−k neighbours in F. The first two moment constraints of Section 13 remain available. Use j=5 inside F and j=1 elsewhere.

```
Σ_{x∈F} m(x) ≥ 112 (29−k) .
3 × 6384 + 8 × 112 (29−k) ≤ 18816 + 6500 + 28n .
28n ≥ 19820 − 896k ,        n ≥ 708 − 32k .
```

For a branch count, take any member of D. Its at least 29 neighbours in S belong to distinct branches other than its own. Thus changes affect at least 30 branches, at least 30−k outside the region.

These conditions are necessary. Replace negative lower bounds by zero for large k.

# 16  How to compare the twelve pairs

Take the old matchings from Study 868 and the two additional branches U,V of Study 869. For each transfer length m from 3 through 14 retain the final U to V matching. Rotate a few images in one attachment to the old graph as specified in Study 870 Section 2.

The region has one Petersen copy before the edit and zero after. Indices start at zero. Each listed row takes the previous image of the next, cyclically. The count k includes U,V.

```
m    k    side    rows           m    k    side    rows
3   12     U     33 18           9   12     U      4  7 21
4   11     U      4  9          10   12     U     26 42 41
5   12     U     39 51          11   12     U     42  5
6   11     U     52  7          12   12     V     25 28
7   12     U     53  3          13   12     U     14  0
8   11     V     37  1          14   12     U     29  3
```

If both versions extend to full graphs, retain all displayed labels. Match the remaining parents arbitrarily and pair the children arbitrarily inside corresponding branches. Sections 14 and 15 apply to every such alignment.

# 17  Necessary changes in the exterior

Insert k=11,12 into Theorem 3. The first column lists transfer lengths. The last two columns bound from below the exterior vertices with changed neighbourhoods and the affected exterior branches.

```
m                  k    order    exterior vertices    branches
4,6               11     628           356               19
3,5,7–14          12     685           324               18
```

For m=14 switch rows 29 and 3 of the matching from U to old branch 1. Only four neighbourhoods differ within the displayed local graphs. Yet if both sides extend, at least 741 neighbourhoods differ globally. Changing the four initial vertices and repairing just a few exterior matchings cannot suffice.

An exterior vertex may change its neighbourhood through an attachment to the interior. We do not require every affected exterior vertex to change an edge whose two ends are exterior.

These bounds compare two putative extensions. They cannot exclude an extension on either side in isolation.

# 18  Verification

P871.lean imports only Std. A duplicate-free exhaustive list represents the finite universe. Moore supplies adjacency, symmetry, irreflexivity, degree, absence of triangles, uniqueness of common neighbours and existence for nonedges. The numerical results use the order 3250 explicitly.

Under common labels, reconstruction and sharp prove the sharp threshold from these graph axioms. The theorem distance gives the small-support isomorphism. The results localSeparation, exterior and branchSpread compare actual induced ten-vertex configurations. An outer pentagon, inner star and five spokes define the Petersen graph.

Separate code reconstructs 24 local graphs, checks permutations and girth, and enumerates Petersen copies at every root. Each hit must have ten vertices, induced degree three throughout and ten reports, one per root. The search uses opposite children on a residual six-cycle as in Study 870 Sections 5 and 18.

# 19  What remains open

The previous local examples show that old matchings and one final matching cannot by themselves force a copy. We now have a complementary restriction. Full extensions disagreeing about occurrence inside a specified region must differ in many neighbourhoods outside it.

The deletion theorem ranges over arbitrary missing sets and extends a prescribed residual isomorphism. It does not provide completions of arbitrary local graphs. The failure at 112 vertices does not exhibit nonisomorphic full graphs.

A positive lower bound requires finding a copy in a single putative host. The present comparison requires extensions on both sides. One next test is to start with a single hypothetical copy-free graph and impose the constraints from adjacent roots on the same exterior matchings.

The finite data come from Studies 868–870 of this repository. Theorems 1 and 2 and the general inequalities of Theorem 3 are independent of those instances.
