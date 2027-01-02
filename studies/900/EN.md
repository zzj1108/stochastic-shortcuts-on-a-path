# The third tip and eighteen matched indices

*Study 900   ·   Hexagon equality and branch reuse*

Zijia Zhang  ·  2027-01-02  ·  Working paper, not peer reviewed

Research, writing and formalization assisted by ChatGPT.

Suppose a degree-57 Moore graph of diameter two has no Petersen copy. Take the three batches of sizes 19, 19 and 17 from Study 898. For shared cell incidences T and outside crossing edges E we prove

```
J = T + E ≥ 520            M + 4E ≥ 2,080
```

This excludes every candidate from 506 to 519 left by Study 899. Equality at 520 forces selection of all three tips of a hexagon. The branch at the third tip preserves a set of eighteen matched indices and its complement of thirty-eight.

At equality one outside branch accounts for at most 156 of the 168 reversal positions across the three sides. These are necessary conditions. Neither attainability nor a positive global Petersen lower bound has been established.

# 02   The base edge and three batches

The graph has 3,250 vertices, no triangles or squares and one common neighbour per nonadjacent pair of distinct vertices. The other neighbours of the ends of a base edge label rows and columns. Each pair of labels has a common neighbour, its grid cell.

```
2 + 112 + 56² = 3,250
```

A cell has two label neighbours and 55 grid neighbours, one in each other row and column. Two nonadjacent cells in different rows and columns have their common neighbour inside the grid.

A rectangle is closed if cyclic orders on its two axes give a simultaneous successor adjacent to each cell. Iterating the row-pair matching from a directed edge recovers the column cycle. Exchanging axes recovers the row cycle. Hence synchronous edges have unique owners when owned. Use the six weights of Study 887, allowing transposes.

```
type    35   45   46   55   56   66
weight  45   40   48   50   60   72
```

# 03   One selection and one cost

Sum the weights to obtain Dₑ. Meeting rectangles with different supports on both axes are partners. Peel those with fewer than nineteen partners repeatedly. Study 898 supplies the following selection at Dₑ ≥ 87,538. Only the selection itself is needed below.

```
batch     A    B    C
centre    z    w    y
size     19   19   17
```

The centres differ. A batch selects distinct grid neighbours of its centre and matches them to distinct receivers. The sender owns the centre edge to the endpoint. The receiver is its partner, contains the endpoint and avoids the centre. Batches share no selected rectangle.

Colour the rectangles by batch. With counts a,b,c at a cell, each rectangle there owns two incident edges. Square exclusion and ownership give distinct mixed endpoint pairs.

```
T = Σ (ab+ac+bc)             M = 4T
```

# 04   Trimming and crossings

Also write A,B,C for the original endpoint sets, with union U. In each pair remove the opposite centre and its neighbours from each side. Each side loses at most one. Disjoint sets lose at most one in total. A double loss would give a shared endpoint or two senders owning the same edge between centres.

Edges between the trimmed sides form a direct matching by square exclusion. Each other pair in different rows and columns has a unique two-step grid crossing. E counts the distinct edges on all these paths over the three pairs owned by none of the selected rectangles.

For side sizes r,s and m direct matches the path count is at least the following. Equal rows and equal columns each exclude at most the size of the smaller side.

```
rs − 2 min(r,s) − m
```

We charge subfamilies while E continues to use the original full collection.

# 05   Paying once per edge

First take A as common left side and keep crossings of AB and AC. If B and C share an endpoint delete its column from AC. Discard the at most one AB path with both ends in C. For the second account exchange A and B.

An endpoint mask lists its original memberships. At a middle t outside U one path uses two edges and two paths share the left arm. The different endpoints have disjoint masks by deletion for one path and by square exclusion for two paths.

Of k arms let h have owner colours in their endpoint masks. These h colours differ. Use one intersection at t per such pair and pay the other arms from E or off-mask endpoint products.

```
k − h + h(h−1)/2 ≥ k−1
```

If two paths go through t, it differs from every centre. Each batch then has at most one endpoint at t by square exclusion. The left end is common and the two right ends differ by column deletion.

# 06   Which internal edges can be added?

A middle inside U belongs to neither participating batch. At such a middle keep one path, initially charging only the edge pointing to A. This leaves internal edges with neither end in A available.

Adjacent endpoints have disjoint masks. Any further internal edge used on an original crossing can be paid from E or at an end lacking its colour. Count an edge only once even if several crossings use it.

Fix a mask colour i at an endpoint. There are at least two rectangles of this colour. For each off-mask colour j charge at most 2aⱼ distinct edges, covered by aᵢaⱼ. Each pair inside the mask still reserves at least four units.

For the formal count orient charges down a rank. Outside U is highest, pure B is above pure C, and A is lowest. This handles both earlier charges and the new pure B to pure C edges.

For instance an AC route through a pure B endpoint first pays the arm to A. When adding the arm to C, pay for it once even if it also occurs on an AB crossing.

# 07   How the hexagon arises

First suppose each pair shares an endpoint and the three points differ. Write v,q,r for the shared points of AB, BC, CA. The centres are pairwise nonadjacent.

```
z — v — w — q — y — r — z
```

The common neighbours of opposite pairs z,q and w,r and y,v are the tips p,s,k. They are selected when they belong to A,B,C respectively. Section 15 treats the other intersection patterns.

Each of v,q,r belongs to just two batches and cannot be a centre, since adjacent centres would share a neighbour. Opposite vertices are nonadjacent since a chord would close a square.

# 08   Fifteen endpoints to compare

An endpoint in only one batch is pure. There are seventeen each in pure A and B and fifteen in pure C. Write m for the trimmed AB direct count and d = 18−m. Both accounts retain the same AB paths after dropping the path from r to q through y.

```
L ≥ 18² − 36 − m − 1 = 269 + d
```

Each account also has twelve units reserved at shared points. On the A side the AC product loses r by trimming and q by the column cut. Only pure C remains on the right. The same is true of BC on the B side.

Fix a pure C point c. There are eighteen possible left endpoints each in AC and BC. Let a,b be direct-match indicators and X,Y the two numbers of grid crossings.

```
X ≥ 16−a              Y ≥ 16−b
```

The left sets depend on the pair. On the A side AB drops v and AC drops r. On the B side BC drops q. This difference determines which witness is restored later.

# 09   Partitioning the crossings

Let i,j count crossings through U in the two groups. An internal AC middle must be pure B and adjacent to c. Thus i ≤ b and likewise j ≤ a.

Among middles outside U let h count those common to both groups, and l,r those exclusive to AC and BC respectively. Here r is a local count, temporarily separate from the hexagon vertex.

```
X = i + h + l            Y = j + h + r
```

A BC-only outside middle t has no neighbour in A. The AC shared point would make a square with c,y,t. Any other A neighbour supplies an AC path. Also t cannot equal y since the BC left endpoint would then have to be the removed point q.

Hence the A account has no AB path there either. Add that BC path. Symmetrically add AC-only paths to the B account.

Here outside means the middle is outside U. It is still in the grid. Membership of an edge in E is decided separately by ownership.

# 10   The two internal arms

If i = 1 an AC path reaches c through a pure B point b′. Section 6 paid the edge towards A, leaving b′c available. Denote this extra unit in the A account by u. Define v′ symmetrically for a pure A edge to c in the B account.

```
u ≥ i              v′ ≥ j
```

If c has distinct direct mates a′ and b′, both are pure. Otherwise one belongs to C or is the AB shared point and hence the mate on both sides.

Then a′,c,b′ is a retained AB path. Triangle and square exclusion rule out direct adjacency and another two-step route. Both edges thus supply the respective extra units even if i or j vanishes.

```
a = b = 1,  c ≠ k    ⇒    u = v′ = 1
```

In either account charge that edge only once for c, irrespective of its number of uses.

In particular u and v′ enter separate accounts. Adding both in one account could duplicate the edge already charged towards its common left side.

# 11   The two prices per column

Let P,Q be the contributions of c to the A and B accounts. The extra paths of §9 and the internal edges of §10 are disjoint charges.

```
P = X + u + r           Q = Y + v′ + l
P + Q = 2(h+l+r) + i+j + u+v′
```

With no direct mates both X and Y are at least sixteen. With two distinct mates both reach fifteen and the spare arms give two more. In either case the sum is at least thirty-two.

With only a B mate, X reaches sixteen and Y reaches fifteen. If i is one, use u. Otherwise j also vanishes and the external union has size at least sixteen. The case of only an A mate is symmetric.

A common mate must be v. Then c meets v and y, hence c = k. Only that column can save two units.

```
P + Q ≥ 32 − 2 × 1{c = k}
```

For example take only a B mate and X = 16, Y = 15. If i = 0 at least one AC middle appears on only one side, adding a unit to the other account. If i = 1 use the spare internal arm.

# 12   Raising the bound to 520

Let g indicate selection of k. Let S sum the nonnegative excesses above the column bounds of §11. The two accounts use the same L paths from §8.

```
J ≥ L + 12 + Σ P
J ≥ L + 12 + Σ Q
2J ≥ 2(269+d+12) + 15 × 32 − 2g + S
2J ≥ 1,042 + 2d − 2g + S
```

Each account spends at most J, so the budget on the left doubles too. In particular

```
J ≥ 520 + d
k ∉ C    ⇒    J ≥ 521 + d
```

An outside edge may occur once per account. Uniqueness within each account is essential. Different pure C points cannot share an added outside middle because they already have the common neighbour y.

# 13   All three tips at equality

Equality J = 520 gives d = 0, g = 1, S = 0 and L = 269. The trimmed AB matching is perfect on eighteen pairs. The points q and r survive in B and A. Their mates must be p and s by uniqueness of the common neighbour of an opposite pair.

```
p ∈ A              s ∈ B              k ∈ C
```

All three tips lie in the specified endpoint sets. A common neighbour of the three would complete Petersen on the hexagon, its three tips and that neighbour.

In column k both mates are v. There is no internal route since the only A or B neighbour of k is v and it meets no endpoint of its own batches. Each route set has at least fifteen paths. Their total contribution is exactly thirty, hence

```
X = Y = h = 15              l = r = 0
```

The two sets of fifteen outside middles agree point by point.

# 14   If an intersection is missing

Assume pairwise nonadjacent centres. Let i,j,c indicate intersections AB, AC, BC and let m,n,l be the direct counts after trimming. These letters are local to §§14–15.

At least m+l−19 points of B have mates in both AB and BC. Equal mates must be the unique possible AC shared endpoint, affecting at most one B point. Every other such B point supplies an AC path.

The mates survive AC trimming since otherwise they share the B point and the A or C centre, making a square. They cannot belong to B since both are adjacent to a B endpoint. The C mate therefore survives column deletion.

The middle is pure B and its C mate is pure C. The A account can add that arm.

```
extra ≥ m + l − 20
```

# 15   Excluding other low-cost cases

In the A account use the product estimates of Study 899 §11. At most c paths are finally discarded from AB. Column deletion lowers the AC direct count by at most one.

```
AB ≥ 270 + (18−m)₊ + 15(1−i) − c
AC ≥ 240 + (16−n)₊ + 14(1−j) − 16c
```

Adding the extra arms from §14 and 4(i+j+c), then interchanging A,B, gives

```
J ≥ 519 + 11(1−i)+10(1−j)+13(1−c)+l−n
J ≥ 519 + 11(1−i)+10(1−c)+13(1−j)+n−l
```

A missing intersection gives J ≥ 530. If all three shared points coincide, that point was already trimmed, giving at least 270+240+12 = 522. Adjacent centres give 529 by Study 899 §17.

Thus the bound of 520 holds for every such selection. At J ≤ 521 the hexagon of §7 is forced.

# 16   The third branch from root v

Return to J = 520. For each neighbour D of v call its 56 other neighbours the children on branch D. Different branches have disjoint child sets. Edges between any two child sets form a perfect matching.

Indeed a child is not adjacent to the other parent by square exclusion. Its unique common neighbour with that parent is the required mate. Interchanging sides gives the inverse.

Write the direct matching of the z,w children as aᵢbᵢ. Starting at aᵢ match into the k children and then to bⱼ on the w branch. This defines the permutation π(i) = j.

```
aᵢ — t — bⱼ              t ∈ N(k) − {v}
```

Let I index the eighteen selected AB direct matches after trimming. We show that π preserves all of I.

This construction uses the whole graph. Children may be coordinate labels outside the grid. Keeping only grid paths would miss two indices below.

# 17   Sixteen witnesses in the grid

The first witness is y, a child of k meeting r and q. Another fifteen come from the common middles of §13. Each t meets k, an A endpoint and a B endpoint.

Neither endpoint can be v since k,v,t would form a triangle. Both therefore survive AB trimming. Nor can t be v since v has no neighbours among its own batches. Two such middles cannot give the same left or right end by square exclusion through k.

The fifteen exclude y since its only A neighbour in the batch is r, already removed from the AC left side.

```
1 + 15 = 16
```

Two positions remain. To recover them we have to use the full graph.

# 18   The two label witnesses

The k column of AC has eighteen candidates, direct mate v and fifteen grid routes. Equal row and equal column must each exclude a point. The same holds for BC. Both sides use the row and column labels of k.

Both labels are also children of k. The eighteen witnesses give eighteen distinct indices on each side. Thus π(I) = I.

Since v and k are adjacent, their rows and columns differ. Neither coordinate witness can use v as an endpoint. Two witnesses at the same left end would meet both k and that end, forming a square. The same argument works on the right.

# 19   Why cycles of length one or two fail

A fixed point would give a triangle with the direct edge. If π exchanges i,j write the direct pairs as a,b and c,d and the reverse middles as x,t. Both are children of k.

```
a — x — d               c — t — b
outer      z — a — b — w — v — z
spokes     zc   ax   bt   wd   vk
inner      c — t — k — x — d — c
```

The branch partition separates the children. Also x and t differ, since equality would close a triangle on ab. In spoke order each inner edge advances by two. This is a Petersen subgraph.

All cycles on I and its complement have length at least three. Every reverse of the eighteen arcs on I must avoid k. Separately, Study 899 §18 gives at least 18 × 13 / 2 = 117 fully selected unordered grid tests on AB alone.

# 20   Counting reuse across three sides

Cycle through z,w,k, always following the unique match into the next branch. The same decomposition can be read by π or its inverse. An s-cycle gives 3s distinct children in cyclic order xᵢ.

```
xᵢ   xᵢ₊₁   xᵢ₊₂   xᵢ₊₃   xᵢ₊₄
```

The first two and the last two points are direct pairs. The middle crossing uses xᵢ₊₂. The reverse uses the unique common neighbour of xᵢ and xᵢ₊₄. Its branch Dᵢ is outside the original three.

This uses the full-neighbourhood form of the reversal test. Count one position per start without adding the opposite reading. The three sides have 54 positions on the eighteen-index part and 114 on the complement.

The two endpoint branches are excluded by square avoidance. The remaining original branch already carries the forward middle, so using it for the reverse would give Petersen by §19.

# 21   The stride-four restriction

Fix one outside branch D. Apply the spacing argument of Study 883 §7 to occurrences of this single branch. If both i and i+4 use D, their middles meet both D and xᵢ₊₄. Square exclusion makes the middles equal.

If i+8 also uses D, the same middle meets both xᵢ and xᵢ₊₁₂. They lie on one original branch so must coincide. Thus 3s divides twelve. Since s ≥ 3, this forces s = 4.

```
s ≠ 4    ⇒    eᵢ + eᵢ₊₄ + eᵢ₊₈ ≤ 2
eᵢ = 1{Dᵢ = D}
```

Sum over starts. Shifts by four and eight simply permute the positions. A non-four cycle contributes at most 2s occurrences. For a four-cycle retain the full allowance of twelve.

For example period six has eighteen positions. Stride four gives two nine-cycles. The ban on three consecutive uses along each nine-cycle allows at most twelve positions for one branch.

# 22   At most 156 uses of one branch

Let a part have m indices and f four-cycles. The remaining length is zero or at least three. Section 21 gives

```
load(D) ≤ 12f + 2(m−4f) = 2m + 4f
m     max f    positions    max load
18      3         54           48
38      8        114          108
56               168          156
```

The parts must be treated separately. Both eighteen and thirty-eight leave remainder two modulo four. These two remainders cannot combine into another four-cycle because π preserves the parts.

Achieving 48 on the smaller part requires three four-cycles using D at all thirty-six positions. The remaining length six is either one six-cycle or two three-cycles. This is a necessary condition only.

At least twelve positions require other outside branches. They are allowed to reuse the same alternative.

# 23   One unit above equality and global sums

At J ≤ 521 there is still a hexagon and m ≥ 17. If the third tip is missing, m is eighteen and the other two tips are selected. AB alone gives at least 102 fully selected grid tests.

If k is selected let W be the union size of its two sets of grid middles. Each price reaches W, so §12 gives W+d ≤ 16. The two sides use 17−X and 17−Y labels. At least 32−X−Y of the two labels are common.

```
1 + h + (32−X−Y) = 33−W ≥ 17+d
```

At most 2d witnesses can be affected by unmatched ends. At least sixteen witnesses survive inside the direct matching.

If total area is at least 28 × 290,472,000, Study 898 gives at least 160 qualifying bases. Take one triple per base and retain base labels.

```
Σ J ≥ 83,200            Σ(M + 4E) ≥ 332,800
```

# 24   Formal and computational scope

P900.lean imports only Std and reports dependencies of 53 theorems. It checks local charges, summation, equality and label counts under incidence inputs. It proves coverage, permutation properties and cycle exclusions from the witness list, and the spacing and 156 bounds from branch incidences and cyclic lists.

The extraction of the batches, construction of charge records, assembly of the witness list from middles and labels, and generation of the cyclic lists still use the written proof and earlier studies. The formalization is not end to end.

The script check.py checks 2,648 column profiles and 42,284 missing-intersection cases. It directly optimizes the larger of the two accounts. It also checks 33 and 1,284 cycle partitions using cyclic binary load maximization.

The open steps are to control the combined capacity of several outside branches and handle J ≥ 521. A Petersen-free candidate has not been excluded.
