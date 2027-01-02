# Crossing paths in three disjoint matchings

*Study 898   ·   A third batch in the 19-core*

Zijia Zhang  ·  2027-01-02  ·  Working paper, not peer reviewed

Research, writing and formalization assisted by ChatGPT.

Suppose a degree-57 Moore graph of diameter two exists without a Petersen copy. At a base of weighted area at least 87,538 retain both batches of nineteen matches from Study 897. A third batch of seventeen can be added. All three middles differ and no rectangle recurs between batches.

There are at least 750 grid paths of length two counted with their batch pairs. Let T count rectangle pairs from different batches with multiplicity by shared cell. Let E count distinct grid edges used on the paths and owned by none of the selected rectangles. Then

```
T + E ≥ 375
M = 4T              M + 4E ≥ 1,500
```

M counts mixed paths between batches, each occupying a distinct endpoint pair. The split between outside edges and shared cells is unresolved. The zero-copy case remains open.

# 02   The base grid and uniqueness

Fix an unoriented edge xy. Rows and columns are labelled by the remaining neighbours of x and y respectively. Their unique common neighbours are the cells. Girth at least five makes the cells distinct. The following count exhausts the graph.

```
2 + 2 × 56 + 56² = 3,250
```

A cell has 55 grid neighbours, one in each other row and each other column. Two in the same row would share both its row label and the original cell. The column proof is identical.

Distinct cells in one row or column already have a common label neighbour. Two nonadjacent cells in different rows and columns have a unique common neighbour in the grid, since no vertex outside it meets both.

All local capacities refer to one base. Global sums retain the base label.

# 03   Rectangles and the 19-core

Put a cyclic order on each of two supports. A closed rectangle requires adjacency to the simultaneous successor at every cell. Allow transposes and identify simultaneous reversal. A directed grid edge recovers the column cycle by iterating its row-pair matching. Interchange axes to recover the row cycle. Thus a grid edge has at most one owner.

Use the six types of Study 887. Write A for cell count and d for weight per cell. Sum Ad over all rectangles for the based area Dₑ.

```
type   35   45   46   55   56   66
A      15   20   24   25   30   36
d       3    2    2    2    2    2
Ad     45   40   48   50   60   72
```

Rectangles meeting at a cell are partners if both axis sets differ. Repeatedly remove rectangles with fewer than nineteen partners to obtain the 19-core. Each peeled rectangle has at most eighteen later or surviving partners.

# 04   Batches and arbitrary extensions

At middle z a record uses a core sender S owning zp and a core partner H containing p but avoiding z. A batch matches distinct endpoints p to distinct receivers H. Each sender gives at most two endpoints. Senders pass through z and receivers avoid it.

```
matches   senders   receivers   rectangles
19        10–19       19          29–38
17         9–17       17          26–34
```

Study 897 supplies two batches of nineteen at 87,538 with distinct middles and disjoint rectangle sets. We retain any two satisfying those conditions. The third avoids every rectangle of the first two, including reuse in the opposite role.

At Dₑ at least 86,917 any first batch of nineteen can also be paired with a disjoint batch of seventeen whose middle is at distance two from the first.

# 05   Why certify seventeen separately?

Removing both batches costs at most 76 × 72 units of area. The residual area may fall below the threshold for nineteen in Study 897. Seventeen matches only require a cover number above sixteen. Repricing at that level leaves enough possible middles.

```
87,538 − 76 × 72 = 82,066
81,264 < 82,066 < 84,802
```

At each cell let m count core rectangles and x those of type 35 in the core. The fringe has c of type 35 and n of other types. Study 887 §5 associates distinct transpositions of the exterior pentagon permutation to these rectangles. A fixed point gives Petersen, so at least three of the 55 labels are outside transpositions.

```
m + n + c ≤ 26         Dₑ ≤ 3 × 26 × 3,136 = 244,608
```

# 06   Two weights on the records

Let a be the shorter receiver dimension. At endpoint p with m≤7 use weight 1/max(a,m−1). At m≥8 let t be the sender's core partner count at p and use 1/max(6,t). Each endpoint carries at most one unit. A receiver meets at most a endpoints, each of weight at most 1/a.

The second system keeps only type 35 within the same core. The short axis has no other free label, so another sender steps outside that support. At most one other occurrence can repeat the long support. With t same-type partners, t≥x−2. Use 1/max(3,t) per record. A receiver sees at most three endpoints.

```
G(x) = 2x min(3,max(0,x−2))/3
W = lcm(1,…,25) = 26,771,144,400
```

G bounds the second mass from below at an endpoint. W clears all record denominators.

# 07   Losses at each cell

At an endpoint fix a core rectangle of dimensions a≤b. Assign each core nonpartner there to an equal axis. Break ties by the physical row axis. Each count u,v is at most one, since three rectangles on one support require six other neighbouring labels.

Let t be the partner count and h count partner steps staying inside the rectangle. Study 887 §§6–7 rules out three internal contacts on a six by six.

```
t = m−1−u−v       0 ≤ h ≤ min(2,2t)
2u+h ≤ a−3        2v+h ≤ b−3
m ≤ 7     f = (2t−h)/max(a,m−1)
m ≥ 8     f = 2t/max(6,t) − h/max(6,m−3)
```

At low multiplicity sum by receiver. At high multiplicity sum first by sender and deduct losses by receiver. The denominator bound follows from at least m−3 partners per sender. Only the sum of f is used as a lower bound on the first mass.

# 08   Prices for shared cells

Use the meeting tests in Study 897 §§12–16. All new integers are in Base898.lean. The first six entry rows describe the core, the next six the fringe. In bridge the rows are core types and columns are fringe types.

```
entry    w   v   p₁   p₂   q₁   q₂   X   Y   Z   J
```

Core pairs cost zero. A core-fringe meeting uses bridge per shared cell. A fringe pair involving type 35 pays the other entry's v. Otherwise add both w values. Two type 35 entries use v₀=2w₀.

In each frame pay for axis steps p, equal supports q and paths of one or two steps in distance classes 22, 23 and 32 at prices X,Y,Z. A partner meeting may also use J from the earlier peeled end. An unordered endpoint pair cannot be reused. Enumerating both axis distance tables verifies coverage.

With h shared rows, k shared columns and e,f steps inside those supports in the other cycles, the axis price in one frame is 2ke p₁+2hf p₂. Add hk q₁ for equal row sets and hk q₂ for equal column sets.

# 09   A new cell certificate

Let H be the capacity cost per cell. Add the three path charges from the free-pair table in Study 897 §14 to (a−3)p₁+(b−3)p₂+q₁+q₂. Split each path cost equally between its endpoints. A core occurrence at a fringe-free cell recovers floor H. Otherwise recover occupied axis costs.

```
L = (2u+h)p₁+(2v+h)p₂+u q₁+v q₂    (n+c>0)
Q = floor min (N f + L)          N = 1,000,000
λ = 861,195       g = 1,797,175       μ = 246,030
```

Use L=floor H without fringe. Minimize over the feasible data of §7. Look up r₀,r₁ in coeff by m and the presence of fringe, for type 35 and other core types respectively.

```
R = x r₀ + (m−x)r₁
R + μ min(2x,16) ≤ 10N m + μG(x)
```

The 10N offset keeps coefficients nonnegative and cancels in summation.

```
m=8           r₀           r₁
n+c=0     9,794,068    9,904,611
n+c>0     9,959,173    9,827,657
```

# 10   Summing the certificate

At a cell write d for total occurrence weight and Y for the shared-cell payments. Allow 18J/A for each fringe occurrence. Sums below run over the cell, with Q limited to core occurrences.

```
λd + ΣH + Σfringe 18J/A + g + N min(2m,16) + 10Nm
                 ≤ 28λ + Y + Σcore Q + R
```

Fix the fringe and use the worst core type. Fix that type and use the worst non-35 fringe type. In each step the expression after meeting charges is linear in the relevant counts. The type 35 fringe count c stays separate. Among 109,620 tests the least slack is one.

Over the base, capacities and peeling budgets pay the meetings after reserving L. Eliminate Q and R by §9 and regroup the two masses F and F₂ by middle to obtain §11.

```
A* + NΣ(min(2m,16)+10m) + ΣL ≤ ΣQ + ΣR
ΣQ ≤ NΣF + ΣL          ΣG ≤ ΣF₂
```

Section 11 defines A*. The last two inequalities sum by endpoint.

# 11   The threshold for seventeen

Let C count cells, with C=3,136 for one base. Here D sums the areas being studied. Since F≤2m and F₂≤2x, take only the larger mass l at each middle.

```
A* = λ(D−28C)+gC
A* ≤ NΣ(F−min(2m,16)) + μΣ(F₂−min(2x,16))
l = max(F,F₂)        V = Σ max(0,l−16)
A* ≤ 1,246,030 V
```

Each endpoint and receiver has load at most one. Cover duality gives matching number at least l. Thus l>16 suffices for seventeen. Each site has l≤52 and contributes at most 36 excess units. A record weighs at most one third. Repeatedly remove seventeen matched records to get K batches sharing no record.

```
B ≥ ceil(V/36)          K ≥ ceil(3V/17)
B = 0   ⇒   Dₑ ≤ floor(3,136(28λ−g)/λ) = 81,263
```

B counts qualifying middles. The K batches may reuse rectangles.

# 12   Adding a third batch

Delete any u rectangles, leaving area at least Dₑ−72u. Recompute the 19-core. Cascading removals enter the new fringe with at most eighteen payments each. The new core is contained in the original one. Read the table after deliberate deletion and before peeling.

```
area ≥   81,264   82,066   82,336   84,802   85,072   87,808
B ≥           1       16       21       68       74      126
K ≥           1       98      131      432      465      799
```

Delete at most 76 rectangles of any two initial batches. At 87,538 at least 82,066 remain. Excluding both old middles leaves at least fourteen candidates. At 87,808 there are at least nineteen. Each yields a valid third batch.

Two distinct middles have at most one common neighbour. Excluding it leaves at least thirteen and eighteen choices respectively, each nonadjacent to at least one old middle.

# 13   A second middle at distance two

Delete only the first batch, costing at most 38 rectangles. Ban its middle and all 55 grid neighbours. Then B≥57 suffices. Substitution in §11 gives the first integer threshold for this estimate.

```
λ(Dₑ−38 × 72−28 × 3,136) + 3,136g
                     > 56 × 36 × 1,246,030
Dₑ ≥ 86,917
```

At 87,538 and 87,808 at least 12 and 18 new middles are available respectively. By diameter two each has a unique common neighbour with the first middle. The new batch here has seventeen matches.

Returning to §12, the three batches use y distinct rectangles, 84≤y≤110. Return to the original core. By Study 892 §19, after u reservations an area strictly above 76,604+72u allows any star of up to 39 leaves. Reserve each choice in turn.

```
Dₑ ≥      leaves in order           total
87,538    123−y    13    12    39    191
87,765    123−y    15    14    39    195
```

# 14   Paths between two batches

Take middles z,w and their matched endpoint sets P,Q. From P remove w and any neighbour of w. Trim Q symmetrically. Adjacent middles have no common neighbour by triangle exclusion. Nonadjacent ones have at most one by square exclusion. Each side loses at most one.

For each remaining p at most one right endpoint shares its row, one shares its column and one is adjacent. The last bound holds because p and w are distinct and have at most one common neighbour. Each remaining q gives a unique grid path p,t,q.

```
z — p — t — q — w
```

The vertex t differs from both middles and is adjacent to neither. For this batch pair it serves at most one p,q since it has at most one common neighbour with each middle.

# 15   At least 750 crossing paths

Place the smaller batch on the left. Batches of sizes m,n give at least (m−1)(n−4) paths. First deduct one on each side and then at most three on the right for each remaining left endpoint.

```
pair    m    n    product       paths
A,B    19   19    18 × 15        270
C,A    17   19    16 × 15        240
C,B    17   19    16 × 15        240
```

Section 14 gives distinct interior cells t within a row. Rows can reuse a cell or even an edge. The 750 paths are counted with their batch pairs.

Disjoint rectangle sets alone do not make the two endpoint sets disjoint. The possible common endpoint matters in this estimate.

For example, trimming nineteen right endpoints leaves at least eighteen. Each surviving left endpoint still has at least fifteen grid connections. None of their interior cells belongs to either original endpoint set.

# 16   Four paths per shared incidence

Colour every selected rectangle by its batch. Let a and b count the red and blue rectangles through t. There are 2a red and 2b blue edges at t. Choose one of each to form a mixed path through t.

```
(2a)(2b) = 4ab
```

A direct edge between the endpoints gives a triangle. A different middle gives a square. At the same middle each edge has a unique owner. Thus each unordered endpoint pair is counted only once. No rectangle can reuse it for a synchronous path of one or two steps.

```
T = Σcells (ab + ac + bc)          M = 4T
```

Here c counts third-colour rectangles. M counts all mixed paths between colours. Only some are paths from §15. The two totals cannot simply be added.

# 17   Charging each path once

Take a path p,t,q from §15 with left and right colours i,j. Call an edge outside if none of the selected rectangles owns it. An unselected rectangle may own it. Use the first applicable rule below.

1. If there is an outside edge, charge one such edge. Use the left one if both qualify.

2. If pt has colour k different from i, charge the colour pair i,k at p.

3. If tq has colour k different from j, charge the colour pair j,k at q.

4. Otherwise charge i,j at t. The two edges have exactly those colours.

In rules 2 and 3 the endpoint belongs to at least two rectangles of its own colour, the sender and the receiver of the match. Thus both charges land at a shared cell.

# 18   At most two uses per outside edge

Within a batch pair an edge occurs at most once. One end is a matched endpoint. The other is an interior t in neither endpoint set. This t determines the whole path.

At each end of the outside edge record membership in the original matched endpoint sets. For a pair i,j using that edge, one end belongs to exactly one of their sets and the other belongs to neither. In the union of the two masks exactly one of i,j occurs.

If k of the three colours occur in that union, at most k(3−k) pairs can use the edge. This is at most two. A colour present at both ends can reduce the count further.

```
allowed pairs       0     1     2     3
masks              34    12    18     0
```

The table checks all six membership bits. E counts distinct outside edges on the paths, so rule 1 charges at most 2E.

# 19   Two colours at one cell

Fix colours i,j at a cell y with counts a,b. Classify y by membership in their original endpoint sets. Count every charge assigned to this cell and colour pair by §17.

With neither membership only an interior charge is possible. It costs at most one and requires ab≥1. Membership in either set makes y adjacent to the corresponding middle, excluding such an interior charge.

With membership only in i, a≥2. Each of the 2b edges of colour j at y can serve at most two pairs involving i, at most 4b≤2ab in total. The other case is symmetric.

With both memberships y was trimmed from both sides of the i,j pair. Each endpoint charge can only come from a connection to the third colour. Now a,b≥2, so

```
2b + 2a ≤ ab + ab = 2ab
```

For example, with a=b=2 and both memberships, at most eight charges apply. Allowing both possible batch pairs in each direction would incorrectly give sixteen.

# 20   Joint capacity bound

Sum §§18–19. Each crossing has exactly one assigned charge by §17, giving

```
750 ≤ 2E + 2T
E + T ≥ 375             4E + M ≥ 1,500
```

This gives a test for proposed configurations. If at most U distinct outside edges are available and at most V mixed endpoint pairs are allowed, then 4U+V≥1,500 is necessary.

```
outside edge cap      0    100    200    300    375
required M        1,500  1,100    700    300      0
```

For a single pair colour only those batches and recompute E and T. Each outside edge pays at most once. With membership on one side the endpoint charge is at most 2b≤ab or 2a≤ab. A common endpoint is trimmed. This gives unit coefficients.

```
19 + 19     E + T ≥ 270
17 + 19     E + T ≥ 240
```

An outside edge for a pair may belong to the third batch.

# 21   When reversed paths give Petersen

At least two of the three middles z,w are nonadjacent. Let v be their unique common neighbour. Suppose the trimmed sets admit two direct matches pq and rs with p,r adjacent to z and q,s to w. Consider the crossed pairs p,s and r,q.

Direct edges form a matching, so the crossed pairs are nonadjacent. Take their unique common neighbours x,y in the whole graph, possibly outside the grid. If both meet the same third neighbour k of v they give the Petersen subgraph of §22.

# 22   Proof and limits of the test

Root the distance-two partition at v. Then p,r are in the z branch and q,s in the w branch. If x=v, the vertices p,v,z give a triangle. If x is adjacent to v then v,z,p,x give a square. Here x differs from z since s is not adjacent to z. Likewise x differs from w.

Thus x and y each belong to a third branch. Equality x=y would give a triangle on the direct edge pq. If both belong to the k branch the ten vertices are distinct. The fifteen required edges are listed below.

```
outer       z — p — q — w — v — z
spokes      zr   px   qy   ws   vk
inner       r — y — k — x — s — r
```

In the spoke order r,x,y,s,k the inner edges advance by two. Every such reversed coincidence produces Petersen. In its absence each pair of direct matches requires two different third branches.

Neither two direct matches nor equal third branches have been forced.

# 23   Global counts and small areas

Assume additionally D≥28C globally, with C=290,472,000. Write b(U) for the number of bases with Dₑ>U. By the per-base ceiling in §5,

```
D ≤ 92,625 U + (244,608−U)b(U)
U        81,263   84,801   86,916   87,537
b(U) ≥    3,712    1,743      524      160
```

Study 897 gives nineteen matches at 84,802. Thus at least 524 bases allow the distance-two selection of nineteen and seventeen. At least 160 allow all three batches and four stars. Fix one triple at each of the latter bases.

```
Σ(T+E) ≥ 60,000         Σ(M+4E) ≥ 240,000
```

Without the area hypothesis use Study 886 §13 and Study 887 §§19–20. R₇ counts claw positions of period at least seven. Δ is five times the total exterior labels outside transpositions over pentagons less 871,416,000. E₀ is the earlier nonnegative correction, unrelated to outside edges.

```
168C + E₀ ≤ 6D + 16R₇ + 54Δ
no 17-batch anywhere   ⇒   16R₇ + 54Δ ≥ 3,637,383,750 + E₀
```

# 24   What has been verified?

Base898.lean starts from the combinatorial data framework of Study 897. It verifies the new prices, summation, cover duality and matching extraction. P898.lean checks residual selections, pruning, row-by-row path construction, local charges, the aggregate bounds and the ten-vertex construction.

The grid data, the interpretation of the residual core, the assembly of local charges into a covering sum, the distance-layer tags and prior inputs are justified in writing. Formal proofs use those explicit hypotheses. An end-to-end derivation from raw Moore graph axioms is still missing.

Independent checks cover 115,992 meetings, 109,620 cell tests, 1,304 local charge profiles and 64 edge masks.

The next problem is to bound E and M for the same selection. A bound on one can leave all demand to the other. Four-star coexistence and a positive global Petersen lower bound remain unresolved.
