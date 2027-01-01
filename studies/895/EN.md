# Nineteen endpoints and distinct receivers

*Study 895   ·   Matching in the 18-core and 19-core*

Zijia Zhang  ·  2027-01-02  ·  Working paper, not peer reviewed

Research, writing and formalization assisted by ChatGPT.

Suppose a degree-57 Moore graph of diameter two exists without a Petersen subgraph. Fix a base edge and use the rectangle partner graph of §2 for both core levels.

If weighted area Dₑ reaches 87,624, nineteen distinct endpoints at a common middle in the 18-core can be assigned to nineteen distinct partner receivers. Each sender supplies at most two endpoints.

At Dₑ at least 87,702 there is a middle in the 19-core admitting the same assignment or having a receiver with at least five eligible endpoints and at least eight mixed pairs. The two middles may differ.

With the extra input D≥28C the thresholds hold at 110 and 64 bases respectively, at a minimum. Guaranteed dispersion in the 19-core and a global positive Petersen count remain open.

# 02   Based rectangles

Fix an unoriented edge xy. Label rows and columns by the other neighbours of x and y. The unique common neighbour of a pair of labels is a cell. Diameter two and girth at least five give 56 by 56 distinct cells. Each cell has 55 grid neighbours, one per other row and column.

Choose cyclic orders on two supports. A rectangle requires adjacency to the simultaneous successor at every crossing. Identify simultaneous reversal and allow transposes. Write A for area and d for weight per cell.

```
type    35   45   46   55   56   66
A       15   20   24   25   30   36
d        3    2    2    2    2    2
```

Two rectangles are partners if they share a cell and differ in both their row sets and their column sets. Use rectangles as vertices and join partners.

# 03   Why distinguish the two cores?

For k equal to 18 or 19 repeatedly peel vertices of degree below k. Write I for the ordinary k-core and F for the fringe in peeling order. The 19-core lies inside the 18-core. Receivers in the lower core need not survive in the higher one.

Allow further arbitrary deletions with the original labels retained. A fringe rectangle has at most k−1 partners in the remaining core and later fringe combined.

Dₑ sums Ad over the retained rectangles of the base. Sum Dₑ over the bases under consideration to get D. Let C count based cells including empty ones. On the whole graph before deletions

```
C = 92,625 × 3,136 = 290,472,000
28C = 8,133,216,000 = 92,625 × 87,808
```

Both global counts use this area lower bound. The local thresholds stand separately.

# 04   Edge owners and multiplicities

A rectangle owns its synchronous grid edges. Iterate the matching of the row pair of a directed grid edge on column labels to recover the column cycle. Exchange axes to recover the row cycle. Thus a grid edge has at most one owner.

Meeting rectangles cannot share an undirected axis step. Starting at a shared transverse label would repeat a grid edge. Each rectangle has exactly two synchronous directions at each cell.

By Study 887 §5 rectangles at a cell occupy different transpositions of the exterior permutation of its pentagon. A fixed point gives Petersen. At least three of the 55 labels lie outside transpositions.

For m core and n fringe rectangles at a cell we obtain

```
m+n ≤ 26          Dₑ ≤ 3 × 26 × 3,136 = 244,608
```

# 05   Records and left capacities

Fix a middle z. Record (S,p,H) if core rectangle S owns zp and its core partner H contains p but avoids z. A receiver may share one coordinate with z.

Form a bipartite graph on endpoints p and receivers H. Unique ownership precludes repeated pairs p,H. The endpoints have distinct rows and columns. For a receiver of size a by b with a≤b write d(H) for its recorded degree.

```
d(H) ≤ a ≤ 6
```

Let s be the matching number. Also duplicate each endpoint with all its receiver options intact. Write b₂ for the matching number after duplication. Each receiver can still be used only once.

One sender supplies at most two endpoints and can therefore serve at most two or four receivers respectively. Senders contain z and receivers avoid it, so these sets are disjoint.

# 06   Cost of a mixed path

Two endpoints p,q already have the path p,z,q. A direct edge gives a triangle and another middle gives a square. If the two edges have distinct owners, a single rectangle cannot use the pair for its own synchronous two-step path either.

Call a pair with different owners mixed. Each sender has at most two endpoints. Among j endpoints the pairs of one owner are disjoint, giving a mixed count at least

```
P(j) = j(j−1)/2 − floor(j/2)
j       2   3   4   5    6    19
P(j)    0   2   4   8   12   162
```

Let T₀ sum actual mixed pairs of recorded endpoints inside each receiver. A pair in several receivers contributes separately for each. Let A₅ count receivers with d(H)≥5.

# 07   Two directions of one sender

The sender S supplies two endpoints. An ordinary matching can use both. Duplicating the endpoints allows up to four different receivers for this sender if enough choices exist.

The nineteen distinct endpoints of Study 894 do not by themselves give nineteen distinct receivers. We need a bound on how much record weight a single receiver collects.

Lines from endpoints to receivers represent eligible records.

# 08   Sorting the losses at an endpoint

At p take a core receiver H. Assign each other core nonpartner there one equal axis. On a tie choose the physical row axis for both rectangles. No three rectangles can share an axis set, since they would need six distinct neighbour labels.

Let u,v be assignment counts in H's local coordinates, each zero or one. Put t=u+v. As sender H has N=m−1−t partners. As receiver let ℓ count partner steps whose proposed middle lies inside H.

```
2u+ℓ ≤ a−3     2v+ℓ ≤ b−3     ℓ ≤ 2N
```

Each assignment uses two neighbour labels. An internal step uses both axes. Also ℓ≤2. Only type 66 needs proof. At the origin, using all residual rows 2,3,4 requires a derangement of these columns to avoid triangles or squares along synchronous paths. Both derangements have two adjacent neighbours, a triangle.

# 09   Receiver weights in the 18-core

Always read multiplicity m at endpoint p. In the 18-core when m≤7 give a record entering H weight

```
w = 1/max(a,m−1)
```

Records with the same endpoint may have different weights. A grid edge has at most m−1 receivers, so their weights sum to at most one. At a middle, H has at most a records and each weighs at most 1/a.

At m≥8 use the sender's partner count N and weight 1/max(6,N). Each edge still carries at most one unit, and each record weighs at most one sixth.

A single receiver may collect records from endpoints of both regimes. Both weights are at most 1/a, so their total is still at most one. This allows direct use of the endpoint matching.

# 10   A quarter per record in the 19-core

In the 19-core always use the sender weight 1/max(4,N). Each grid edge carries at most one unit, each record at most a quarter. The receiver total is at most d(H)/4, which can exceed one.

Write j for the sender denominator floor, six for the 18-core and four for the 19-core. When using sender weights, temporarily admit internal middles. Each sender gives 2N/max(j,N).

Every sender has at least m−3 partners. Now deduct internal steps by receiver. Each costs at most 1/max(j,m−3). The total valid weight at the cell is at least the sum of the following f over its core occurrences.

```
I₁₈, m ≤ 7     f = (2N−ℓ)/max(a,m−1)
otherwise      f = 2N/max(j,N) − ℓ/max(j,m−3)
```

Use the second formula only in a cell sum. Its first term counts by sender and its second by receiver.

# 11   Adjusting a triple by axis length

Apply a correction only for the 19-core at m=3. On the three rectangles join each assigned nonpartner pair, marking its physical axis and the length of that axis. Each physical axis contributes at most one edge. A pair is assigned only once.

Write e₆ for the number of incident assigned edges of length six and t for total assigned degree. Set

```
Z = 83,000 × e₆ × (2 [t=2] − 1)
```

If a length-six edge touches a degree-two vertex the other end has degree one. The two contributions cancel. Two degree-one ends give a negative sum. Length-five edges contribute nothing. Thus ΣZ≤0 on every triple. Set Z=0 elsewhere.

For example a path with marks five and six has corrections 0, 83,000 and −83,000 in order. Swapping local coordinates does not change a mark.

# 12   Internal steps and meeting bills

Use the capacity counting of Study 894 with two new price schedules. In P895.lean the entry table lists the six core types followed by the six fringe types. Each row gives ten integers

```
w   v   p₁   p₂   q₁   q₂   x   y   z   T
```

Use w for same-class demand and v across classes. Core w and T vanish. The p prices count internal neighbour labels, q counts equal supports, x,y,z price endpoint classes and T pays for partners. Here v,z denote prices.

Core meetings make no demand. By §8 their used label capacity includes at least the following J, where v₂ counts nonpartners assigned to the second axis.

```
J = p₁(2u+ℓ) + p₂(2v₂+ℓ) + q₁u + q₂v₂
```

Let Q(m,i) be the floor of the minimum below over the admissible integer records of §8. Use zero at m≤1.

```
1,000,000 f + J + Z
```

# 13   Meetings involving the fringe

Suppose h rows and l columns are shared. In one receiver frame let e,g count the other's undirected axis steps within shared labels. Indicators α,β mark equal row and column sets. For the other's forward one- or two-step paths with both ends inside, count N by shortest cyclic distances in the receiver.

```
V = 2p₁le + 2p₂hg + hl(q₁α+q₂β)
    + xN₂₂ + yN₂₃ + zN₃₂
```

Use the applicable demand prices W₁,W₂. For every meeting with at least one fringe rectangle test

```
(W₁+W₂)hl ≤ V₁+V₂+P
```

The earlier peeled fringe endpoint pays on a partner edge. P is the lesser T for two fringe vertices, or the unique fringe T for a mixed meeting. It is zero for nonpartners.

Enumerate distance tables of shared label pairs on each axis. Margins come from cycle subsets and common steps are excluded. For double steps use distance one at length three and count distance two twice at length four. See Study 892 §§9–11.

# 14   Checking the available capacity

A receiving cell has a−3 and b−3 internal neighbour slots and at most one equal set per axis. J within the core and V for meetings involving the fringe use slots of different senders.

The simultaneous period is at least five, so a rectangle's one- and two-step paths never repeat an unordered pair. Across rectangles a repetition yields a triangle, square or shared edge. Subtract the receiver's own paths to get these remaining counts per unit area.

```
type    35   45   46   55   56   66
22       0    0    0    1    1    1
23       0    0   1/2   0    1    1
32       0    0    0    0    0    1
```

Multiply the two distance valencies, halve and remove own use to recover the table. The capacity price Hᵢ per unit area satisfies

```
Hᵢ = (a−3)p₁+(b−3)p₂+q₁+q₂
      + c₂₂x+c₂₃y+c₃₂z
Σ V + Σ J ≤ Σ A Hᵢ
```

# 15   Two integer certificates

For core type i and fringe type j at multiplicities m,n use the expressions below. Here j is a type index.

```
Iᵢ = λdᵢ + Hᵢ − (m−1)wᵢ − nvᵢ − Q(m,i)
Fⱼ = λdⱼ + Hⱼ + (k−1)Tⱼ/Aⱼ − (n−1)wⱼ − mvⱼ
mIᵢ + nFⱼ + g + 2,000,000 min(m,9) ≤ 28λ
k          λ           g         U
18      679,199      39,971    87,623
19      654,896      22,271    87,701
```

Replace each class by its own worst type, with zero coefficient for an empty class. Check all 13,608 cases with m+n≤26 per scheme, clearing denominators by 1,800. The minimum slacks before scaling are 3/20 and 4/5 respectively.

Linear optimization only selected the prices. Lean checks the integer tables, the triple correction and the summation of §16. U is the area ceiling of a base without a qualifying middle.

# 16   From endpoints to middles

Sum the cell inequalities. Each meeting contributes demand once per shared cell. Pay it using §§13–14 and the peeling order to obtain

```
λD + gC + 2,000,000 Σ min(m,9) + Σ J
    ≤ 28λC + Σ Q
```

By §§10–12 the quota sum is at most one million times total record weight plus ΣJ. Regroup the same records by middle z and let F(z) be the weight there.

```
h(z) = ceil(F(z)/2)       X = Σ max(0,h(z)−9)
```

Each sender has two directions worth at most one unit each, so h(z)≤m(z). Both sums run over the same cells. Cancel the truncated terms to get

```
λD + gC ≤ 28λC + 2,000,000 X
```

A middle qualifies when F(z)>18. With no such middle at a base, X=0 there and Dₑ≤U=floor(3,136(28λ−g)/λ).

# 17   Dispersion is forced in the 18-core

Take a qualifying middle in the 18-core. Each endpoint and each receiver carries at most one unit. Every vertex cover has size at least F(z)>18. Bipartite matching and cover duality gives s≥19.

The nineteen assignments use at least ten senders. Among the 171 pairs of endpoints at most nine have a common owner. At least 162 are mixed.

The diagram shows the two cores at one base. The nineteen assignments can use rectangles between the two levels. Section 18 changes the weights in the inner core.

# 18   Five contacts in the 19-core

At a qualifying middle in the 19-core take a minimum cover of size s. A left vertex carries at most one and a right vertex at most d(H)/4. No vertex exceeds 3/2, so s≥13. Extend the excess to all receivers.

```
72 < 4F(z) ≤ 4s + Σ max(0,d(H)−4)
```

Let n₅,n₆ count receivers of degree five and six. The excess sum is n₅+2n₆. These receivers contribute at least eight and twelve mixed pairs respectively. Since 8n₅+12n₆ is a multiple of four, we obtain

```
4s + 2A₅ ≥ 73          24s + T₀ ≥ 440
s ≤         18     17     15     13
A₅ ≥         1      3      7     11
T₀ ≥         8     32     80    128
```

Thus failure to assign nineteen endpoints forces five contacts in one receiver. They could come from just three senders.

# 19   Two uses per endpoint

Keep the same middle as in §18. Duplicate each endpoint and its records. Total weight is 2F(z)>36. Each copy still carries at most one unit, and each receiver carries at most d(H)/2. Write b₂ for the new matching number.

```
144 < 8F(z) ≤ 4b₂ + 2 Σ max(0,d(H)−2)
```

The right side is even and at least 146. For d between zero and six, 2 max(0,d−2)≤P(d). Thus

```
4b₂ + T₀ ≥ 146
```

If no receiver contains a mixed pair, 37 different receivers can be selected simultaneously using each endpoint at most twice. One sender serves at most four receivers.

This places a cap of two on each endpoint used. It does not guarantee two disjoint choices for each of nineteen prescribed endpoints.

# 20   How often can one receiver fill up?

Fix a type 66 receiver H and count over all external middles. If z has six recorded endpoints inside H there is one per row and column. List columns by row, translating to start at zero.

Synchronous paths of one or two steps forbid the corresponding jumps. Check the following restrictions on permutations modulo six. There are 24 admissible permutations before normalization, all satisfying the last line.

```
c(i+1) ≠ c(i)+1      c(i+2) ≠ c(i)+2
c(i+3) = c(i)+3
```

Each full reception therefore uses three pairs opposite on both axes. Only 18 exist and middles cannot repeat a pair. Let a₅,a₆ count middles giving exactly five and six contacts at this fixed H.

```
a₆ ≤ 6             a₅ + 2a₆ ≤ 36
```

For the second bound use the four parity blocks. Five and six endpoints give at least one and two within-block pairs. They consume the remaining 36 pairs of class 22 even when the owner is the same.

# 21   Global counts and the remaining case

Let B count qualifying middles. Since h≤26 we have X≤17B. On the full graph assume D≥28C and round X up first. Let N(U) count bases above the corresponding ceiling U of §15.

```
D ≤ 92,625 U + (244,608−U) N(U)
k       X ≥           B ≥        N(U) ≥
18    5,805,229      341,485       110
19    3,234,551      190,268        64
```

Cells are counted with their bases. The two rows can use different middles and cannot be added. A base meeting the higher area threshold meets both.

Without the area assumption use the long-period count R, pentagon excess Δ=L−871,416,000 and nonnegative correction E from Study 887 §§19–20. If no middle qualifies anywhere at the indicated level, use D≤92,625U to obtain

```
168C + E ≤ 6D + 16R + 54Δ
k = 18      16R + 54Δ ≥ 102,813,750 + E
k = 19      16R + 54Δ ≥  59,465,250 + E
```

# 22   Nineteen assignments and four stars

Let Dₑ≥87,624. Reserve any nineteen matched endpoints with their receivers from §17. They use nineteen receivers and ten to nineteen senders. The total number x of reserved rectangles satisfies 29≤x≤38.

Next choose stars in the original 19-core. Study 892 §§19–20 permits arbitrary exclusions. With y already used, for at most 44 leaves require Dₑ>80,077+72y. For at most 39 leaves the threshold becomes 76,604+72y.

```
leaves         72−x       39       39       39
used before      x        73      113      153
76,604 + 72 × 153 = 87,620 < 87,624
x + (73−x) + 40 + 40 + 40 = 193
```

The first star has 34 to 43 leaves. Each step excludes only previously used rectangles. All 193 distinct rectangles belong to the 18-core and the four stars also belong to the 19-core. Host cells may overlap.

# 23   A packing when no receiver mixes

At Dₑ≥87,702 take the qualifying 19-core middle of §19. If T₀=0 reserve 37 different receivers with their assigned records. One sender supplies at most four records and at most 26 rectangles pass through z. The total reservation x is between 47 and 63.

```
leaves         90−x      30       30       39
used before      x       91      122      153
x + (91−x) + 31 + 31 + 40 = 193
```

The first star has 27 to 43 leaves. Apply the two thresholds of §22. All 193 rectangles in this selection are in the 19-core.

Mixed pairs can occur even at s≥19, so T₀=0 is a stronger condition. The general case uses both matching bounds of §§18–19.

# 24   Verification scope and open step

P895.lean imports only Std. It checks both integer certificates, the labelled triple correction, bipartite matching and cover duality, the endpoint duplication bounds, the antipodal restriction and both star selection orders.

The text constructs the records, justifies incidence identities and capacity and weight bounds, and interprets assignments and mixed paths in the host. Lean derives conclusions from these interfaces and earlier inputs. Construction of all data directly from the graph axioms remains incomplete.

The independent check covers 231,984 meeting cases, 27,216 cell tests and 324 quotas. It cross-checks matching sizes before and after duplication on all 4,096 three-by-four bipartite graphs.

The next question is which assignments can disappear between the two core levels and whether five-contact congestion can be avoided at the same time. Four-star coexistence and the zero-Petersen case remain open.
