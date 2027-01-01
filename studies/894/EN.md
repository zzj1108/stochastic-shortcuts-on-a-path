# Ten partner matches and nineteen endpoints

*Study 894   ·   Mixed two-step paths in the 19-core*

Zijia Zhang  ·  2027-01-02  ·  Working paper, not peer reviewed

Research, writing and formalization assisted by ChatGPT.

Suppose a degree-57 Moore graph of diameter two exists without a Petersen subgraph. If the weighted area of §3 satisfies D≥28C, at least 304 bases each have a cell z with all the following properties.

Ten different sending rectangles through z can be matched to ten different partner receivers avoiding z in the same 19-core.

Across all eligible records at z there are at least nineteen different neighbours. Mixed two-step paths occupy at least 162 pairs among them.

If nineteen distinct neighbours cannot be assigned distinct receivers, one receiver contains at least four neighbours and loses at least four internal pairs.

Section 21 gives a trade-off without the area hypothesis. A global positive Petersen bound remains open.

# 02   Cells and rectangles

Fix an unoriented base edge xy. Label rows by neighbours of x other than y and columns by neighbours of y other than x. Girth at least five and diameter two give each row and column label pair a unique common neighbour, called a cell. The cells are distinct.

```
2 + 112 + 56² = 3,250
```

The other 55 neighbours of each cell meet every other row and column once. A repetition gives a short cycle through a label. Thus any two rows, and likewise any two columns, carry a perfect matching.

Give two sets of labels cyclic orders. A rectangle requires every cell of their product to be adjacent to its simultaneous successor. Identify simultaneous reversal. Allow transposes. The table gives the types, areas and weights per cell.

```
type     35   45   46   55   56   66
A        15   20   24   25   30   36
d         3    2    2    2    2    2
```

# 03   The 19-core and area

Use rectangles at one base as vertices. Partners share a cell and have different row sets and different column sets. Join partners and repeatedly peel vertices of degree at most 18. The remainder I is the ordinary 19-core. The ordered fringe F consists of the peeled vertices.

Allow arbitrary subsequent deletions. Keep the original classes. Each remaining fringe rectangle has at most 18 partners later in the order or in I combined.

Sum Ad over retained rectangles at base e to obtain Dₑ. Over a collection of bases let D be the area sum and C count all cells including empty ones. For the full collection the reference values are

```
C = 92,625 × 3,136 = 290,472,000
28C = 8,133,216,000
```

A host vertex appearing at different bases counts separately. Sections 4–19 do not assume D≥28C.

# 04   Ownership of a grid edge

Say a rectangle owns its synchronous grid edges. Given a directed such edge, iterate the matching of that row pair on column labels to recover the column cycle. Use the column matching to recover the row cycle. Different rectangles cannot own the same grid edge.

Meeting rectangles cannot share an undirected row step either. Starting from the same row at a common column would repeat an edge. The same argument applies to columns.

Study 887 §5 maps rectangles at a cell to distinct transpositions among the 55 exterior labels of the associated pentagon. A fixed point would yield Petersen. Since 55 is odd, at least three labels remain outside transpositions.

Writing m and n for core and fringe multiplicities at a cell gives

```
m+n ≤ 26        Dₑ ≤ 3 × 26 × 3,136 = 244,608
```

# 05   Two different matchings

Fix a cell z. Record (S,p,H) if the core rectangle S owns the edge zp and its core partner H contains p but avoids z. H may contain one axis label of z. Only partner records are used.

The first bipartite graph has S on the left and H on the right. A matching uses every rectangle at most once, since left rectangles contain z and right ones avoid z. At most one parallel record may be chosen.

The second graph replaces the left vertex by p and retains H on the right. Unique ownership makes this graph simple. Let s be its maximum matching size. One sender can contribute two endpoints.

Write k for the number of distinct endpoints occurring and d(H) for right degree in the second graph. Endpoint rows and columns are distinct, so d(H)≤6.

# 06   Which pairs are occupied?

Take distinct endpoints p,q. The path p,z,q already exists. A direct edge closes a triangle and a second middle closes a square. If the two edges have different owners, no rectangle can connect them by its own synchronous two-step path.

Call a path with two owners mixed. Pairs with one owner are disjoint since each sender has only two directions. A lower bound for the number of mixed pairs on k endpoints is

```
P(k) = k(k−1)/2 − floor(k/2)
P(4) = 4    P(5) = 8    P(6) = 12    P(19) = 162
```

Different middles at a base cannot repeat an endpoint pair. Let M sum P(k) over all cells. It bounds distinct mixed pairs from below. Study 893 used the endpoints of chosen matchings. Here we use the full support of eligible records.

# 07   Three rectangles at one cell

At endpoint p fix a core receiver H. For each other core rectangle there that is a nonpartner of H, assign one equal axis. On a tie assign the physical row axis for both rectangles.

At most two rectangles through a cell have a given axis set. Three need six distinct neighbour labels but at most five others exist. Assignments on each physical axis therefore form a matching.

Write t(H) for the number of assigned nonpartners of H. At m=3 each axis has at most one pair, giving at most four directed incidences in all.

```
Σ t(H) ≤ 4            (m = 3)
```

# 08   Eligible records and internal losses

Use local coordinates of H with a≤b. Let u,v be the assigned nonpartner counts on its two axes, each zero or one. Let ℓ count directed steps from partners whose prospective middle z lies inside H.

Each assigned nonpartner occupies two neighbour labels on its assigned axis. Each internal partner step occupies one on each axis. These labels are distinct and avoid H's own neighbours.

```
t = u+v ≤ m−1       2t+ℓ ≤ 2(m−1)
2u+ℓ ≤ a−3          2v+ℓ ≤ b−3
```

Also ℓ≤2. Only type 66 needs checking. Put p at the origin. If all three residual rows 2,3,4 occur, their columns permute 2,3,4. Synchronous two- and three-step paths exclude diagonal entries, leaving

```
(3,4,2)       (4,2,3)
```

In either case two neighbours are joined along H, a triangle.

# 09   Weights determined at the endpoint

Weight each record using core multiplicity m at its endpoint p. For m≤5 give it weight 1/max(3,m−1). For m≥6 use as denominator the number n(S) of partners of its sender at that cell.

```
m−3 ≤ n(S) ≤ m−1        (m ≥ 6)
```

A grid edge carries at most one unit and a sender at most two. Each record weighs at most one third, so each receiver also carries at most two units.

Define f per receiver at endpoint p. Total eligible weight there is at least the sum of f over receivers at that cell.

```
m ≤ 5     f = (2m−2−2t−ℓ) / max(3,m−1)
m ≥ 6     f = 2 − ℓ/(m−3)
```

For the second formula sum first by sender. Temporarily admit internal middles, giving exactly two units per sender. Deduct internal steps by receiver, losing at most 1/(m−3) per step.

# 10   Charging the missing records

Assign nonnegative integer prices by type and peeling class. Let p₁,p₂ price internal neighbour labels and q₁,q₂ price equal axis sets. Each receiving cell has a−3 and b−3 label slots and at most one equal set on each axis.

Separate interactions within the core. By §8 the missing records use actual capacity of at least the following value.

```
J = p₁(2u+ℓ) + p₂(2v+ℓ) + q₁u + q₂v
```

If a nonpartner also gives an internal step, charge only its assigned axis. Even a tie uses just the assigned axis. The slots are unavailable when pricing meetings involving the fringe.

Define the correction below. Its sum at each cell is nonpositive by §7. This couples a receiver's worst case to the other receivers at that cell.

```
m = 3     Z = 330,000t − 440,000
m ≠ 3     Z = 0
```

# 11   A triple cell with a six by six

For a fixed multiplicity and type take the following minimum over the admissible u,v,ℓ of §8. Set it to zero at m≤1.

```
Q(m,i) = floor min (1,000,000 f + J + Z)
```

Consider core type 66 with m=3. Here p₁=p₂=108,731 and q₁=q₂=0. Each additional internal partner step adds 217,462 to J but subtracts a third of a million from the weighted term. At fixed t the largest possible ℓ is worst.

```
t    ℓ       J          Z      floor(total)
0    2    434,924   −440,000      661,590
1    1    434,924   −110,000      658,257
2    0    434,924    220,000      654,924
```

Thus Q(3,66)=654,924. Counting eligible records alone gives zero in the last row. Let F₀ be the weight of all records. Summation gives

```
Σ Q ≤ 1,000,000 F₀ + Σ J
```

# 12   Pricing meetings involving the fringe

The entry table of P894.lean lists the six core types followed by the six fringe types, both in §2 order. Each row contains

```
w    v    p₁    p₂    q₁    q₂    x    y    z    T
```

Use w for meetings in the same class and v across classes. Core w and T vanish. Here v,z are prices. Consider a meeting involving the fringe. In receiver H let h,l count shared rows and columns. The other rectangle has e,g undirected axis steps internal to the common labels. Indicators α,β mark equal axis sets.

Count the other rectangle's forward one- and two-step paths ending and starting in H by shortest cyclic distances in H. Its bill on the H side is

```
V = 2p₁le + 2p₂hg + hl(q₁α+q₂β)
    + xN₂₂ + yN₂₃ + zN₃₂
```

Each axis step has two ends and any shared transverse label is possible. This gives the first two terms.

# 13   Testing the meetings

Let W₁,W₂ be the applicable w or v. For partners set P to the lone fringe T or to the lesser T when both are fringe. Nonpartners have P=0. For each meeting test

```
(W₁+W₂)hl ≤ V₁+V₂+P
```

On each axis classify unordered pairs of common labels in a three by three table by their two cyclic distances. Margins come from cycle subsets. The top left entry is zero since steps cannot be shared. Enumerate all nonnegative integer tables, even potentially unrealizable ones.

Forward single steps use distance one. Double steps use distance two except on length three, which uses distance one. Length four doubles the distance-two count. Multiply the two axis counts for the same step length and price by receiver distances. Swap coordinates for a transposed second frame.

Each fringe rectangle pays at most 18 times. For two fringe partners the earlier vertex pays, covering the lesser price.

# 14   Disjoint capacity charges

At a cell in H, no two senders can use the same neighbour row label or the same neighbour column label. An equal set occurs at most once per axis. The J of §10 uses only core pair slots. The V of §12 uses slots involving the fringe.

The synchronous period is at least five, so one rectangle never repeats an unordered endpoint pair among its one- and two-step paths. A repetition across rectangles gives a triangle, a square or a shared edge. After H's own paths the capacities per unit area are

```
type    35   45   46   55   56   66
22       0    0    0    1    1    1
23       0    0   1/2   0    1    1
32       0    0    0    0    0    1
```

Multiply the two distance valencies, halve, then subtract own use to get each c. Total priced capacity per unit area is

```
Hᵢ = (a−3)p₁+(b−3)p₂+q₁+q₂
     + c₂₂x+c₂₃y+c₃₂z
```

# 15   An integer certificate per cell

Let i be a core type and j a fringe type. Use the respective price rows. Take the two integers below and perform the cell test.

```
λ = 667,814          g = 109,706
Iᵢ = λdᵢ + Hᵢ − (m−1)wᵢ − nvᵢ − Q(m,i)
Fⱼ = λdⱼ + Hⱼ + 18Tⱼ/Aⱼ − (n−1)wⱼ − mvⱼ
mIᵢ + nFⱼ + g + 2,000,000 min(m,9) ≤ 28λ
```

For every pair of nonnegative counts with m+n≤26 and all type pairs clear denominators with 1,800. Separate maxima over the two classes cover arbitrary type mixtures. An empty class has coefficient zero.

Linear optimization selected the prices. The certificate uses integers. A separate program reconstructs all 162 quotas from rational values and tests the 13,608 cell inequalities. Minimum slack is zero.

# 16   Summing and cancelling

Sum §15 by cell. Each meeting contributes W₁+W₂ at every shared cell. Core pair demand vanishes. Section 13 covers the other meetings. The fringe budget pays all P.

Section 14 gives ΣV+ΣJ≤ΣAHᵢ. Rearranging gives

```
λD + gC + 2,000,000 Σ min(m,9) + Σ J
    ≤ 28λC + Σ Q
```

Cancel J by §11. Regroup records from endpoints p to middles z. Write F(z) for their total weight there and put

```
h(z) = ceil(F(z)/2)      X = Σ max(0,h(z)−9)
```

Each sender carries at most two units, so h(z)≤m(z). The endpoint and middle sums range over the same cells. The truncated terms cancel.

```
667,814 D + 109,706 C ≤ 28 × 667,814 C + 2,000,000 X
```

# 17   From weight to ten matches

In the first graph every vertex cover meets all records. Each vertex carries at most two units. By bipartite matching and cover duality the maximum matching has size at least h(z). The code gives an inductive proof in Bip.dual.

In the second graph each endpoint carries at most one unit, so k≥2h(z)−1. Call a middle qualifying if h(z)≥10. At such a middle

```
F(z) > 18     k ≥ 19     P(k) ≥ 162
```

The diagram includes two endpoints from one sender. The two dashed lines mark occupied mixed pairs. The two endpoints on same-colour edges do not count as a mixed pair.

# 18   Congestion inside receivers

At a qualifying middle take a minimum vertex cover of the second graph, of size s. Each left vertex carries at most one unit and each right vertex at most d(H)/3. Account for excess over one on the right.

```
18 < F(z) ≤ s + Σ max(0,d(H)−3)/3
```

Extend the sum to all receivers. Let A₄ count those with d(H)≥4. Let T₀ sum mixed pairs among the recorded endpoints inside each receiver, allowing repeats across receivers.

```
d(H)           4     5     6
P(d(H))        4     8    12
```

Each excess is at most one, and twelve times the excess is at most the mixed count. Excess comes in thirds. The strict bound above gives

```
s + A₄ ≥ 19            12s + T₀ ≥ 220
```

For example s≤15 forces at least four receivers with four or more endpoints each, and T₀≥40.

# 19   Counting pairs and middles

Let B count qualifying middles. Since h≤m≤26, one middle contributes at most 17 units of excess. The function P of §6 is nondecreasing. For 10≤h≤26 we have

```
P(2h−1) = 2(h−1)²
2(h−1)² − 64(h−9) = 2(h−17)²
X ≤ 17B              64X ≤ M
```

Section 16 gives the following table. Round X up before bounding B and M. Each row uses a single base with weighted area at least the first entry.

```
Dₑ          X        B        M
87,293       1        1       64
87,350      20        2    1,280
87,638     116        7    7,424
87,808     173       11   11,072
```

These are uniform bounds. Section 17 improves the first row to M≥162. M includes all middles. T₀ instead counts by receiver.

# 20   Adding the global area hypothesis

Now take all bases without deletions and suppose D≥28C. Sections 16 and 19 give

```
X ≥ 15,933,261       B ≥ 937,251
M ≥ 1,019,728,704
```

If a base has no qualifying middle, X=0 there gives

```
Dₑ ≤ floor(3,136(28λ−g)/λ) = 87,292
```

Write N(q) for the number of bases with Dₑ>q. The cap in §4 gives

```
D ≤ 92,625q + (244,608−q) N(q)
N(87,292) ≥ 304      N(87,637) ≥ 101
```

Thus at least 304 bases each have ten partner matches and nineteen eligible endpoints. At least 101 bases also meet the four-star threshold of §22.

Under the same area assumption Study 893 guaranteed four partner matches and, separately, nine external matches. All ten here require partnership. A chosen matching of ten uses only ten of the endpoints.

# 21   Removing the area hypothesis

Transport children around the three branches of a claw. Each cycle of length k contributes 3k positions. R counts positions of period at least seven. Sum five times the number of exterior labels outside transpositions over pentagons to get L. Put Δ=L−871,416,000.

Use the nonnegative correction E from Study 886 §13 and Study 887 §§19–20. For the full undeleted graph, without assuming D≥28C, we have

```
168C + E ≤ 6D + 16R + 54Δ
191,199,127,392,000 + 667,814 E
    ≤ 667,814(16R + 54Δ) + 12,000,000 X
```

Eliminating D using §16 gives the second inequality. If no middle qualifies anywhere, rounding separately at each base gives

```
16R + 54Δ ≥ 286,767,000 + E
Δ = 0   ⇒   R ≥ 17,922,938
R = 0   ⇒   Δ ≥ 5,310,500
```

At Δ=R=0 the area hypothesis of §20 follows directly.

# 22   Packing with four stars

Let Dₑ≥87,638. By §19 choose any qualifying middle and reserve the twenty rectangles of any ten partner matches there. Each star, centre and leaves included, must avoid them and all earlier stars.

Study 892 §§19–20 gives a selection criterion after excluding x used rectangles. If Dₑ>U+72x take the required star and trim any excess leaves.

```
leaves       x         U       U+72x
  41        20      80,077     81,517
  42        62      80,077     84,541
  44       105      80,077     87,637
  39       150      76,604     87,404
20 + 42 + 43 + 45 + 40 = 190
```

Alternatively take the original stars of 54, 49, 44 and 39 leaves first. Remove only the four centres. Each costs at most 72, leaving Dₑ≥87,350. At least two middles still qualify. The matches may then reuse former leaves.

# 23   Why four endpoints can fall short

Separate both axes of a type 66 receiver by parity into four three by three blocks. Each block has 18 pairs of class 22. The receiver uses nine by its own two-step paths. A second type 66 alternating on the same triples needs the remaining nine.

Two endpoints from distinct senders in the same block remove one available pair and prevent that placement. Five endpoints from different senders in the receiver suffice by pigeonhole.

Four endpoints in separate rows and columns can occupy four different blocks at the level of parity alone. These coordinates illustrate a counting limitation. No Moore graph embedding is claimed.

```
(0,0)     (2,1)     (1,2)     (3,3)
```

Section 18 also allows a sender to occur twice. The next question is how to constrain these repetitions and the possibility of nineteen separate receivers.

# 24   Verification boundary

P894.lean uses Lean 4.19.0 with Std. It proves mixed-route exclusion, matching and cover duality, the triple-cell correction, capacity pricing and integer certificates. It derives both matching conclusions, the congestion trade-off and aggregate bounds from record and incidence data.

The manuscript constructs the records from a Moore graph and accounts for label and pair capacities, peeling order and reindexing. The earlier inequality of §21 and the star criterion of §22 enter as inputs. The complete reduction from the graph axioms is outside the formal proof.

The independent program rebuilds the distance tables, checks 115,992 meetings and recomputes the tests of §15 and later numerical consequences. The archive includes both papers, sources, logs and page digests.

The argument leaves four-star coexistence possible. A positive Petersen count remains unresolved here.
