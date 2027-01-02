# Shared endpoints and reversed paths

*Study 899   ·   Three matchings in the 19-core*

Zijia Zhang  ·  2027-01-02  ·  Working paper, not peer reviewed

Research, writing and formalization assisted by ChatGPT.

Suppose a degree-57 Moore graph of diameter two exists without a Petersen subgraph. At a base of weighted area at least 87,538 take the three batches of sizes 19, 19 and 17 from Study 898.

Let T count rectangle pairs from different batches with multiplicity by shared cell. Let E count distinct crossing edges owned by none of the selected rectangles. We raise the previous bound of 375 to

```
J = T + E ≥ 506             M + 4E ≥ 2,024
```

At least 154 directed crossings admit a reverse path in the grid. If J ≤ 512 the three centres lie on a single hexagon and at least 152 reversal tests have all four ends in the original selection.

These are necessary conditions. A positive global Petersen lower bound remains open.

# 02   The grid at a base edge

The graph has 3,250 vertices, no triangles or squares, and a unique common neighbour for each nonadjacent pair of distinct vertices. At an edge xy use the other neighbours of x and y as row and column labels. Their unique common neighbours are the grid cells.

```
2 + 2 × 56 + 56² = 3,250
```

Girth five makes all these vertices distinct. A cell has two label neighbours and 55 grid neighbours. They occupy every other row and every other column once. A repeated row gives a square through its row label. The column argument is identical.

Nonadjacent cells in different rows and columns have a unique two-step path inside the grid. Cells sharing a row or column use a label outside the grid. A reversal test needs this distinction in both directions.

Two endpoints of different batches can coincide even though the rectangles are different. Each application of square exclusion must therefore distinguish its two fixed vertices.

# 03   Rectangles and the three batches

A closed rectangle has cyclic orders on its row and column supports. Every cell is adjacent to the simultaneous successor. Allow transposes and identify simultaneous reversal. Iterating the row-pair matching from a directed edge recovers the column cycle. Switching axes recovers the row cycle. Thus ownership of a synchronous edge is unique.

```
type    35   45   46   55   56   66
weight  45   40   48   50   60   72
```

The weights sum to Dₑ. Meeting rectangles are partners when both axis supports differ. Repeatedly peel rectangles with fewer than nineteen partners to obtain the 19-core.

At z a core sender owns zp. A core partner containing p but avoiding z is the receiver. Endpoints and receivers are each distinct within a batch. Study 898 supplies three batches with distinct centres at Dₑ ≥ 87,538. No rectangle occurs in two batches in any role.

# 04   Keeping the counts fixed

Write A, B, C for the batches, zᵢ for the centres and Pᵢ for their original endpoint sets. Colour the selected rectangles by batch. Let a, b, c be their three counts at a cell. An endpoint belongs to at least two rectangles of its own colour, the sender and the receiver.

```
T = Σ (ab + ac + bc)           M = 4T
```

Each rectangle owns two edges there. A red and a blue give 4ab choices. An unordered endpoint pair determines the middle by square exclusion and determines the colours by edge ownership. Thus M counts distinct mixed endpoint pairs.

For each pair take every grid crossing after the trimming in §5. E counts the distinct edges on these paths outside the synchronous edge sets of all selected rectangles. An unselected rectangle may own such an edge. Later path deletions leave E, T and all colours fixed.

E is computed with all three batches present. Recolouring just two batches would change E and prevents simply adding three two-batch bounds.

# 05   Trimming and direct matches

For centres z and w remove w and its neighbours from the left, and symmetrically on the right. Adjacent centres have no common neighbour, and nonadjacent centres have only one. Each side loses at most one. Let sᵢⱼ indicate intersection of the two original endpoint sets.

If both sides lose a point, nonadjacent centres lose the same point. For adjacent centres the two senders would both own zw, which is impossible. When sᵢⱼ = 0 there is at most one loss in total.

The direct edges between trimmed sets form a matching. Otherwise one point and the opposite centre have two common neighbours. Write mᵢⱼ for its size. Adjacent centres would give a square with any direct match, so then mᵢⱼ = 0.

Each remaining nonadjacent pair in different rows and columns gives a crossing p,t,q.

# 06   Deleting one shared column

Fix A on the left and take only AB and AC. If B and C share an endpoint q, delete its column from AC unless already trimmed. This column belongs to the endpoint product and is unrelated to grid columns.

Discard from AB any path whose two ends both belong to C. There is at most one, since each of A and B shares at most one point with C. No such loss occurs if B and C are disjoint.

Trimming excludes both ends belonging to A or to the opposite batch. Column deletion excludes both ends of AC being in B. Therefore the two ends of each retained path share no batch membership.

The right sets of the two products are now disjoint. A physical path that once had both batch labels can occur only once.

A crude subtraction of all potential duplicates in a product costs up to nineteen. Deleting a column also reduces the allowances for equal rows, equal columns and direct adjacency.

# 07   Two paths through one middle

Let U be the union of the original endpoint sets. A point’s mask lists the batches selecting it as an endpoint. In p,t,q the middle t differs from both participating centres by trimming and is adjacent to neither by triangle exclusion.

Each pair has at most one path through t since t shares at most one neighbour with each centre. Two retained paths there share the left end p and have different right ends. Then t differs from all three centres. The three masks are disjoint by square exclusion.

With one path, §6 already ensures disjoint masks. If k edges are used there, exactly k−1 paths remain.

# 08   Charging outside the union

First let t lie outside U. Call the edge from t to y aligned if its owner has a colour in the mask of y. Charge one unit for each other edge, using E or an intersection product at y from a colour outside its mask.

Let h arms be aligned. Their colours are distinct since their endpoint masks are disjoint. Thus the intersection sum at t is at least h(h−1)/2.

```
k − h + h(h−1)/2 ≥ k − 1
k    h=0    h=1    h=2    h=3    paths
2     2      1      1      —       1
3     3      2      2      3       2
```

For example, if two paths share the left arm and only it is aligned, each right arm pays once. When both right arms are aligned their meeting at t already supplies one unit.

# 09   Charging inside the union

If t belongs to U, it cannot be an endpoint of A or of the current right batch. It belongs to the third batch, so only one retained path is possible there. Charge just the edge pointing to the left endpoint p.

Adjacent t and p have disjoint masks, since a common membership would give a triangle with its centre. If the edge has a selected colour, at least one end lacks it. Pay there, breaking ties once. Without a selected colour use E.

An edge pointing into U from outside has only one possible orientation. With both ends in U the charged edge points from outside A’s endpoint set into it. Again only one orientation is possible. At any given middle we list each arm once.

The formal proof sorts the two ends of each directed charge (t,p). If two records reverse each other, the orientation rules contradict one another. Thus distinct directed entries give distinct undirected edges.

# 10   A reserve at shared endpoints

Fix y in U and choose one colour i in its mask. At least two rectangles of colour i contain y. For each colour j outside the mask the number of distinct j-edges paid here is at most 2aⱼ.

```
2aⱼ ≤ aᵢ aⱼ
```

All products between two colours inside the mask are unused. Each is at least four, with three such products for a triple mask. Each pair of batches shares at most one endpoint. Intersection charges at middles occur only outside U, separately from this account.

Let N count the paths retained in §6 and let i, j, c indicate intersections AB, AC, BC respectively. Summing §§7–9 gives

```
J ≥ N + 4(i + j + c)
```

For example, a point in A and B with two rectangles in each and three in C can pay for six C-edges while still reserving the full four units from AB.

# 11   Bounding each endpoint product

Write r and s for the left and right sizes. Equal rows remove at most min(r,s) pairs. The same holds for columns since the grid neighbours of a centre have distinct rows and columns. After removing m′ direct matches there remain at least

```
rs − 2 min(r,s) − m′
```

Here r is 18 or 19. With original right size L, at most u extra column deletions and intersection indicator b, §5 gives

```
L−1−u ≤ s ≤ L          r+s ≥ 18+L−b−u
```

Substitute both values of r and use m′ ≤ min(r,s). A subscript plus denotes the positive part.

```
L    u    lower bound before discarding AB via C
19   0    270 + (18−m′)₊ + 15(1−b)
17   0    240 + (16−m′)₊ + 14(1−b)
17   1    225 + (15−m′)₊ + 14(1−b)
```

For example, the last row at r = 18, s = 15 starts with 270 pairs and loses at most 30 coordinate conflicts and 15 direct matches, leaving 225. If b is zero, at least one dimension increases.

# 12   Combining the two anchors

Put d = (18−mAB)₊ and e = (16−mAC)₊. When c = 0 add the first two rows and the reserve of §10. When c = 1 use rows one and three, allowing the loss of one AB path.

```
270 + 225 − 1 + 12 = 506
J ≥ 506 + d + (e−1)₊
```

If any indicator vanishes, even after adjusting the reserve we get J ≥ 513+d+e. If all are one and d = 0, the two trimmed AB sides have eighteen points each and match perfectly.

If the BC point q is deleted from AC after trimming, it survives in AB. Its mate p cannot be the C centre since A and C have a common neighbour. Nor is p adjacent to that centre, by the triangle with q. Thus AC loses a direct match. If q was already trimmed, sixteen columns remain. Either way the full e is retained.

In detail, when deletion lowers the direct count from m to m−1, the term (15−(m−1))₊ equals (16−m)₊.

# 13   Low cost forces a hexagon

Interchange A and B without changing T or E. Take the larger of the two lower bounds.

```
d = (18−mAB)₊
f = max((16−mAC)₊, (16−mBC)₊)
J ≥ 506 + d + f − 1{d>0 and f>0}
```

When J ≤ 512 all three pairs share endpoints. If two shared points agree, all three do. Then trimming already removed this point, and there is no extra AB loss.

```
J ≥ 270 + 240 + 12 = 522
```

Thus the three shared points are distinct. Write z, w, y for the centres and v, q, r for the shared points in cyclic order. Each pair of centres has a common neighbour and is nonadjacent. The six vertices are distinct. All six edges of this grid hexagon have selected senders.

```
z — v — w — q — y — r — z
```

# 14   Completing the direct matching

For the next argument J can be large. Triangle exclusion gives a nonadjacent pair z,w among the centres. Let v be their unique common neighbour. Their full neighbourhoods each have 56 points after deleting v.

```
L₀ = N(z) − {v}           R₀ = N(w) − {v}
```

For any left point p, we have p distinct from and nonadjacent to w. Take the common neighbour q of p and w. If q were v then p,z,v would form a triangle. Hence q lies on the right. Uniqueness gives a unique mate. Reversing the two sides gives the inverse map.

Index this perfect matching by pᵢqᵢ. The direct matching of §5 is its restriction to the trimmed sets. Even when the two batches share no direct match, every trimmed point still has a mate in the full neighbourhood.

# 15   One reversal test

Choose two distinct indices i,j and denote the matched pairs by p,q and r,s. Uniqueness rules out adjacency across p,s and r,q. Let x,y be the common neighbours of these crossed pairs. For now they may lie outside the grid.

```
p — x — s              r — y — q
```

Viewed from v, x cannot equal v because v,p,z would form a triangle. Nor can x be adjacent to v because v,z,p,x would form a square. Here x differs from z since s is not adjacent to z. The argument for w is symmetric.

Thus x has a branch k, the unique common neighbour of v and x, different from z,w. The same holds for y. Section 21 proves that equal branches give Petersen. Our hypothesis requires distinct branches in every test.

# 16   At most five exclusions per index

Let I index the trimmed left points with mates in the grid and K the analogous right points. The centre w has just two non-grid neighbours, so at most two further points are lost on the left. Likewise on the right. Put a batch of nineteen on the left.

```
sizes     I ≥    K ≥
19,19      16     16
19,17      16     14
```

Fix j in K. From I exclude i = j. Also exclude the following four coincidences. Each removes at most one i since the pᵢ are distinct grid neighbours of z and the qᵢ are distinct grid neighbours of w.

```
row(pᵢ) = row(qⱼ)      col(pᵢ) = col(qⱼ)
row(qᵢ) = row(pⱼ)      col(qᵢ) = col(pⱼ)
```

Each remaining i gives two grid middles. Both ends of the original direction pᵢ to qⱼ are selected.

# 17   Directed and unordered counts

Let H count directed tests for all nonadjacent centre pairs with the pair label retained. Fix the left and right side for each pair. The choice of i,j determines the direction.

```
19,19   Hᵢⱼ ≥ 16 × (16−5) = 176
19,17   Hᵢⱼ ≥ 14 × (16−5) = 154
```

Always H ≥ 154. An unordered index pair contributes at most two directions, so there are at least 77 labelled unordered tests. Both ends of the reverse path may come from the completed matching.

Adjacent centres have both s and m zero. Include this pair in one of the two products of §12 to obtain J ≥ 513+16 = 529. Consequently

```
J ≤ 528    ⇒    H ≥ 176 + 154 + 154 = 484
```

H needs only the original direction selected. The next count needs both directions selected. The two counts overlap.

For example, if only pᵢ and qⱼ are selected and both paths stay in the grid, H counts one and R counts zero. With all four ends selected H counts two and R counts one.

# 18   All four endpoints selected

Keep just the m direct matches whose two ends are in the trimmed sets. The left and right index sets now coincide. Apply §16 to this common set. Each unordered test contributes both directions. The number per batch pair is at least

```
F(m) = m(m−5)₊ / 2
```

Adjacent centres have m = 0 so the bound still holds. Let R count unordered tests with all four endpoints selected and both paths in the grid, retaining batch pair labels.

```
R ≥ F(mAB) + F(mAC) + F(mBC)
```

Let a denote mAB and b the smaller of the other two counts. Since F is nondecreasing, it suffices to substitute 20 × 18 integer pairs in this bound and the constraint of §13.

```
0 ≤ a ≤ 19       0 ≤ b ≤ 17
R ≥ F(a) + 2F(b)
```

Swapping the indices interchanges the paths without a fixed point. Division by two needs no rounding. For five matches the four coordinate exclusions can account for all four alternatives in this estimate.

# 19   Cost versus reversal tests

Each row sets an upper limit on J. The two middle columns show one minimizer of the integer relaxation of §18. No graph attaining these points has been constructed.

```
J ≤       a     b      R ≥
506      18    16      293
507      17    15      252
512      17    10      152
520      12     7       56
523      10     6       31
528       6     5        3
529       5     5        0
```

For J ≤ 512 the values d = 1 and f = 6 use the six units of slack in §13. Here F(17) + 2F(10) = 102 + 50. Lean checks in the kernel that every allowable integer pair gives at least 152.

At J = 506 the direct counts are 18,16,16. This gives 117 + 88 + 88 = 293. It counts required branch separations.

Each fully selected test contributes two directions to H. In particular J = 506 implies H ≥ 586.

# 20   Two tips at equality

Return to the hexagon of §13 with J = 506. The AB matching is perfect. The point q survives on B and r survives on A. Let p be the A mate of q and s the B mate of r.

```
z — v — w — q — y — r — z
z — p — q          w — s — r
```

The points r and q already meet through y and cannot be adjacent, so the two matches differ. Call the common neighbours of the three opposite pairs the tips. Two tips p and s are selected. The third tip k is the common neighbour of v and y.

An edge vy would close the square v,w,q,y. The tip k differs from z and w. Take the common neighbour x of p and s, possibly outside the grid. If x is adjacent to k, §21 gives Petersen.

Thus the three tips have no common neighbour. Selection of the third tip remains unproved.

# 21   Ten vertices from equal branches

Use §15. If x,y have the same branch k, the outer cycle, spokes and inner cycle are

```
z p q w v z       zr px qy ws vk       r y k x s r
```

The three branches at v are disjoint and separate from the first layer. Equality x=y would give a triangle with pq. All ten vertices are distinct. In spoke order the inner edges advance by two.

# 22   Implications for global counts

Add the global area hypothesis D ≥ 28C₀ where C₀ = 290,472,000 and D sums Dₑ over bases. Use the per-base ceiling 244,608 of Study 898. Let n count bases reaching 87,538.

```
28C₀ ≤ 92,625 × 87,537 + 157,071 n
n ≥ 160
```

Fix one triple on each such base. Keep all base labels in the following sums.

```
Σ J ≥ 80,960        Σ(M + 4E) ≥ 323,840
Σ H ≥ 24,640
```

A physical path may recur at different bases. Without the area hypothesis the local statements still apply wherever the three batches have been found.

The former sum of 60,000 rises to 80,960. We still need an upper bound on J for the same selection or a proof of at least one equal-branch reversal.

For a local application, E ≤ 300 forces M ≥ 824. If M ≤ 848 also holds then J ≤ 512, so the hexagon and the 152 tests are compulsory as well.

# 23   Independent checks

The script check.py enumerates three membership bits directly. It checks 17,446 endpoint profiles and 576 middle profiles. It then checks 20,928 profiles of trimmed dimensions, column deletion and changes in direct counts.

Independent enumeration of all three direct counts reproduces all seven rows in §19. These are numerical relaxations. Realizability of each profile in the graph is not assumed.

We also check §21 on two small graphs. The first joins disjoint two-subsets of a five-set. The second has vertices (a,u,v) with a in {0,1} and the other coordinates modulo five. At fixed a,u join differences ±(1+a) in the last coordinate. Across layers use

```
(0,u,v) ~ (1,k,uk+v)
degree   tests    equal    distinct copies
3           30       30               1
7       15,750   15,750             525
```

The small cases test construction and deduplication only. They give no extrapolation to degree 57.

# 24   Scope and remaining gap

P899.lean imports only Std under Lean 4.19.0. Starting with symmetric adjacency, triangle and square exclusion and the diameter-two common-neighbour condition, it proves mate uniqueness, the third branch property and the ten-vertex construction. From indexed matches with grid conditions it constructs reversal tests row by row and sums them.

Given local incidence records, the cost proof checks non-repetition of unordered charges, both cell inequalities, product estimates, the two anchors and numerical consequences. There are 47 theorem dependency reports.

The grid construction, batch selection, assignment of paths to the tables, verification of their inputs and pairing of directed tests rely on the text and Studies 887, 897 and 898. The formal derivation from raw graph axioms is incomplete.

A next step is to control reuse of a branch across tests. Distinct tests may still use the same two branches.
