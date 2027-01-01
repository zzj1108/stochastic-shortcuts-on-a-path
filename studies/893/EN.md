# Mixed two-step paths and four stars in the 19-core

*Study 893   ·   Matching at a common external middle*

Zijia Zhang  ·  2027-01-02  ·  Working paper, not peer reviewed

Research, writing and formalization assisted by ChatGPT.

Suppose a degree-57 Moore graph of diameter two exists without a Petersen subgraph. Assume also D≥28C in the notation of Study 892. At least 101 bases each satisfy both conclusions below.

At one cell z, nine distinct core rectangles supply grid edges reaching nine other distinct core rectangles, all avoiding z. Mixed two-step paths use all 36 pairs of the nine endpoints.

Reserving these 18 rectangles still permits four more stars, disjoint in rectangle vertices.

```
leaves        43     42     44     39
rectangles    18 + 44 + 43 + 45 + 40 = 190
```

The endpoints are distributed across receivers. Exhaustion inside a single receiver has not been forced.

# 02   Based rectangles

Fix an unoriented edge xy. Label rows and columns by the other neighbours of x and y. Each row and column have a unique common neighbour called a cell. The triangle and square exclusions give a 56 by 56 grid of distinct cells. Each cell has 55 grid neighbours, one in each other row and column.

Choose cyclic orders on two supports. Each crossing must be adjacent to its simultaneous successor. Reversing both cycles gives the same rectangle. Allow transposes. Write A for area and d for cell weight.

```
type      35   45   46   55   56   66
A         15   20   24   25   30   36
d          3    2    2    2    2    2
```

Rectangles are vertices of the partner graph. Join meeting rectangles at one base if both their row sets and their column sets differ. Stars need not be induced. Distinct rectangles may share cells.

# 03   Global input and local thresholds

Let Dₑ sum Ad at base e and let D be the global sum. C counts cells with their bases. Appearances of a host vertex at different bases count separately.

```
C = 92,625 × 3,136 = 290,472,000
28C = 8,133,216,000
```

Studies 886 §§13–14 and 887 §§19–20 give the inequality below. R counts claw positions of period at least seven. L is five times the total exterior pentagon positions outside transpositions. E is their nonnegative correction.

```
168C ≤ 6D + 16R + 54(L−871,416,000) − E
```

The pentagon minimum with R=0 gives D≥28C. Sections 4–18 do not require this extra lower bound. Our main local threshold Dₑ≥87,638 is the one used for the four stars in Study 892.

# 04   Edge ownership and the original core

A directed grid edge identifies two matchings. Iterating the row matching gives its column cycle and the column matching gives its row cycle. Distinct rectangles at the same base cannot own the same grid edge. Meeting rectangles cannot share an undirected axis step either, by starting from any common transverse label.

By Study 887 §5 each rectangle through a cell yields a distinct transposition on the 55 exterior labels of its pentagon. A fixed point would give a Petersen copy. At least three labels remain, so cell multiplicity is at most 26.

Peel rectangles of degree at most 18 to obtain the ordinary 19-core I and the ordered fringe F. Allow any further deletions. Retain the original classes. Later degrees in the fringe are still at most 18, including all surviving core partners.

# 05   Two bipartite graphs at a middle

Fix a base and cell z. On the left take the remaining core rectangles S containing z. On the right take the remaining core rectangles H avoiding z. Record (S,p,H) if S owns a synchronous step from z to p and p lies in H.

External matching uses all such records. Partner matching additionally requires S and H to be partners. External means that z lies outside the cells of H. It may share one axis label with H.

Select records without repeating a rectangle on either side. Parallel records for a given S,H may be retained, of which a matching uses at most one. Write ν(z) for the maximum matching size, separately for the two rules.

Each left rectangle has two available grid neighbours. At most six neighbours of z lie in a right rectangle since their rows are distinct.

# 06   Which endpoint pairs are exhausted?

Take k matched records at z. Distinct left rectangles imply distinct pᵢ, since otherwise a grid edge has two owners. Every two chosen endpoints have a mixed route.

```
pᵢ → z → pⱼ                 i ≠ j
```

A direct edge would form a triangle. A different middle would form a square. A two-step route in one rectangle cannot use the pair either. Its middle would have to be z and its two edges have different owners.

Thus all unordered pairs of the k endpoints are occupied. Distinct middles at one base cannot repeat an endpoint pair. Taking one maximum matching at each middle gives

```
M = Σᶻ ν(z)(ν(z)−1)/2
```

This counts distinct selected pairs. It does not require all pᵢ to lie in any one H.

# 07   A four-sender example

The diagram shows a matching of size four. Sᵢ owns the edge from z to pᵢ, where Hᵢ receives it. All four receivers avoid z. The left panel shows actual grid edges. Each line on the right marks a consumed pair only.

```
k = 4     6 pairs        k = 9     36 pairs
```

Any line on the right becoming a host edge would close a triangle with two edges on the left. To convert these exclusions to a loss at a particular rectangle we still need to know which endpoints belong to its support.

# 08   Losses at a receiving cell

Count now at an endpoint p belonging to m remaining core rectangles. Fix one of them as receiver H of size a by b. Each other rectangle has two grid edges at p leading to prospective middles z, for 2(m−1) choices.

On one axis H excludes the current label and its two neighbours. Other senders cannot reuse a neighbour label. A middle in H consumes internal slots on both axes. Equality of an axis set between S and H consumes at least one internal slot.

Let δ bound losses from z inside H and let η bound total losses under the partner rule. Use η=a+b−6. For δ take the smaller axis allowance, with the improvement for 66 proved in §9.

```
type     35   45   46   55   56   66
δ         0    1    1    2    2    2
η         2    3    4    4    5    6
```

# 09   Internal edges on a six by six

Number both cycles of H from zero to five and put p=(0,0). Apart from its two synchronous neighbours, p can have internal neighbours only in rows and columns 2,3,4. If all three exist, call their columns in row order j,k,l.

```
j ≠ 2       k ≠ 3       l ≠ 4
```

Equality in the first or last position would close a triangle with an existing two-step path. Equality in the middle would close a square with a three-step path. Two permutations remain.

```
(3,4,2)      (4,2,3)
```

Both join p to two cells already connected by a synchronous edge, still a triangle. At most two additional internal neighbours are possible. We use this restriction from Study 887 §§6–7 for matching between different owners.

# 10   Weighting each record

For the external rule give each valid record weight 1/max(3,m−1), with m evaluated at its endpoint p. Each edge of a sender has at most m−1 receivers. Its two edges together carry at most two units.

At z a receiver gets at most six records, at most one from any neighbour by unique ownership. Each weighs at most one third. The total weight per receiver is therefore at most two as well.

Before summing at p, each receiver contributes at least the following amount, where positive part means max(0,x).

```
f₁(m,H) = max(0,2m−2−δ) / max(3,m−1)
```

For the partner rule with m≤5 retain these weights and replace δ by η. Section 8 bounds the excluded choices even when supports repeat.

# 11   Rescaling at high multiplicities

For the partner rule at m≥6 start with the sender S. Let n be its number of partners among other core rectangles at p. At most one other rectangle repeats each axis set of S. Three with the same set would require six different neighbour labels, exceeding five.

```
m−3 ≤ n ≤ m−1         weight = 1/n
```

Temporarily allowing middles inside a receiver, each sender emits exactly two units on its two edges. Now remove invalid records. Each receiver loses at most δ records, each weighing at most 1/(m−3).

```
f₀(m,H) = 2 − δ/(m−3)       m ≥ 6
f₀(m,H) = max(0,2m−2−η) / max(3,m−1)   m ≤ 5
```

Use the large-m formula only after summing over the cell. It counts gross weight by sender and losses by receiver. The weight ceiling at either vertex of the bipartite graph remains two.

# 12   From weights to disjoint records

At a middle z any vertex cover meets each record at least once. Total weight is at most twice its size. Here is an inductive proof of the bipartite matching fact we use.

Delete an edge e. By induction obtain a matching and a cover no larger than it. If the cover also meets e we are done. If the matching misses both ends of e, insert e and add an endpoint to the cover.

Otherwise choose an incident matching edge f. Apply induction to the original graph deleting only f. It remains to handle two covers missing e and f respectively. Suppose the shared endpoint u is on the left.

Left intersection and right union cover the graph. Left union and right intersection also work after adding u. Their combined size increases by at most one. The smaller cover is no larger than the larger matching. Exchange sides for a shared right endpoint.

# 13   Excess matching size

Index the partner rule by 0 and the external rule by 1. Use thresholds r of 3 and 8 respectively. Define X, B and M, where B counts based cells above threshold.

```
X = Σᶻ max(0,ν(z)−r)
B = Σᶻ [ν(z)>r]       M = Σᶻ ν(z)(ν(z)−1)/2
```

There are at most m(z) senders at z. By §12 total weight there is at most 2ν(z). Sum the same records from their endpoints p using §§10–11 to obtain

```
Σₚ Σ(H) f(m(p),H) ≤ 2 Σᶻ min(m(z),r) + 2X
```

The inner sum runs over core receivers at p. Endpoints and middles range over the same grid. Sections 14–18 show that for large area the first term on the right cannot suffice.

# 14   Different prices within and across classes

We adapt the distance tables of Study 892 using two meeting weights. For each rule the twelve integer rows in entry of P893.lean follow core then fringe, in the type order of §2. The ten entries in each row are

```
w     v     p     s     q     u     x     y     z     T
```

Use w when both classes agree and v when they differ. The next two prices pay for internal neighbour labels and the following two for equal supports. Prices x,y,z are for endpoint pairs of distance classes 22, 23, 32. T pays for partner edges.

Core T is zero. A fringe to core edge is paid by the fringe. Between fringe partners the earlier pays, so the smaller T suffices in the test. Each fringe vertex pays at most 18 times. No such fee is available to nonpartners.

# 15   Testing a meeting

In receiver coordinates let h,l be the shared row and column counts. The sender has e internal row steps and g internal column steps. Indicators α,β mark equal supports. N counts forward one- or two-step sender routes with both ends inside, classified by shortest cyclic distances in the receiver.

```
J = 2p l e + 2s h g + hl(qα+uβ)
    + xN₂₂ + yN₂₃ + zN₃₂
```

Check the next inequality for each meeting. W is the applicable w or v from §14 and P is the available partner fee. Swap axes before evaluating the second receiver when frames differ.

```
(W₁+W₂)hl ≤ J₁+J₂+P
```

Classify common label pairs on each axis in a three by three table of their two distances, with top left zero. Margins come from cycle subsets. Enumerate all nonnegative tables and multiply directed step counts across axes as in Study 892 §§9–11.

# 16   Avoiding double charges

As in Study 892 §§5–8 the average allowance per receiving cell is H below. Each c is the endpoint capacity per unit area after the receiver's own routes are removed.

```
H = (a−3)p + (b−3)s + q+u
    + c₂₂ x + c₂₃ y + c₃₂ z
type    35   45   46   55   56   66
22       0    0    0    1    1    1
23       0    0   1/2   0    1    1
32       0    0    0    0    0    1
```

A sender cannot repeat an endpoint pair within its one- and two-step routes because the simultaneous period is at least five. A repetition across rectangles gives a triangle, a square or a shared edge.

Here we bound only routes of individual senders. Mixed routes are deduced separately from the matching weights in §13. We never add a mixed request back to the available capacity.

# 17   Combining both classes at one cell

Take m core and n fringe rectangles at a cell with m+n≤26. Let Q be the floor of 1,000,000f. For core type i and fringe type j use the following quantities.

```
Iᵢ = λdᵢ + Hᵢ − (m−1)wᵢ − nvᵢ − Q(m,i)
Fⱼ = λdⱼ + Hⱼ + 18Tⱼ/Aⱼ − (n−1)wⱼ − mvⱼ
mIᵢ + nFⱼ + g + 2,000,000 min(m,r) ≤ 28λ
rule     r        λ         g
 0       3     917,780   110,897
 1       8     714,964   251,684
```

Maximizing separately in the two classes covers every mixture. An empty class has coefficient zero. The integer test clears denominators by 1,800. The diagram shows the two roles of each grid cell.

# 18   The combined inequality

For any set of bases and any restriction as above let C count all cells at those bases including empty ones. D counts only the remaining rectangles. Summing by cell, the within-class and cross-class charges give exactly the meeting demand of §15.

Use §15 for pairs, §16 for route and label capacities and the fringe order to obtain the following inequality. Q is summed over core occurrences only.

```
λD + gC + 2,000,000 Σ min(m,r) ≤ 28λC + Σ Q
```

Since Q≤1,000,000f, applying §13 cancels the truncated multiplicities on both sides.

```
λD + gC ≤ 28λC + 2,000,000 X
```

The argument uses the original 19-core. After deleting rectangles use the remaining multiplicities and retain the original fringe order.

# 19   Global counts of pairs and middles

Matching size is at most 26. Compare k(k−1)/2 with the positive part of k−r for integers zero through 26. The best factors are 5 and 15, attained at k=5,6 and k=15,16 respectively.

```
rule 0        X ≤ 23B         5X ≤ M
rule 1        X ≤ 18B        15X ≤ M
```

Substitute D≥28C and C=290,472,000. Round up X first. Every entry below is a lower bound.

```
rule      X             B             M
 0    16,106,237      700,272     80,531,185
 1    36,553,578    2,030,755    548,303,670
```

B counts middles admitting at least four partner matches or at least nine external matches, respectively. Choose matchings separately under each rule. The two rows cannot be added.

# 20   Sharing a base with four stars

At a base with X=0, solving §18 gives an integer ceiling U on Dₑ. At any base Dₑ≤244,608. Let N(q) count bases with Dₑ>q.

```
D ≤ 92,625 q + (244,608−q) N(q)
q          N(q) min     condition
86,704        648       ν₁ ≥ 9 somewhere
87,429        224       ν₀ ≥ 4 somewhere
87,637        101       four stars + both
```

The last row uses the four-star threshold of Study 892. Applying §18 separately to every base above that threshold gives the following minimum counts.

```
Dₑ ≥ 87,638        X       B         M
partner            96      5        480
external          334     19      5,010
```

Middles for different rules need not agree. M ranges over all middles, including those below or at the threshold.

# 21   Deleting all four large centres

At a base with Dₑ≥87,638, Study 892 §20 gives four disjoint stars of 54, 49, 44 and 39 leaves inside the original 19-core. Take any such selection and delete its four centres. Each costs at most 72.

```
D′ ≥ 87,638 − 288 = 87,350
X₁ ≥ 231       B₁ ≥ 13       M₁ ≥ 3,465
```

Even avoiding all four centres, at least 13 middles each still support nine external matches. Those matches may use original leaves.

At a base reaching 87,808 one needs at least six rectangle deletions to destroy all size-four partner witnesses and at least sixteen to destroy all size-nine external witnesses. Destruction means that no middle reaches the stated size.

# 22   Reserving the matching first

Again let Dₑ≥87,638. First reserve the 18 rectangles of any nine external matches at one middle. Select stars in the remaining original core. Alternatively reserve the eight rectangles of four partner matches.

```
reserved    leaves in order       total
   18       43   42   44   39       190
    8       51   44   44   39       190
```

Let x count used rectangles. The cuts U for 54, 44 and 39 leaves in Study 892 §§19–20 are 86,932, 80,077 and 76,604. If Dₑ>U+72x we can take that star and trim excess leaves.

```
reserved     four values of U+72x
   18      81,373   84,541   87,637   87,404
    8      87,508   84,397   87,637   87,404
```

Within each selection rectangles are distinct, while host cells may overlap.

# 23   An exclusion inside one receiver

Fix a further 6 by 6 rectangle H. Split it into four nine-cell blocks by the parities of both cyclic coordinates. Each block has eighteen pairs at distance two on each axis. H uses nine. Another 6 by 6 alternating on the same triples needs nine more.

Two matched endpoints in the same block differ in both row and column. By §6 their pair is unavailable to either synchronous family. That block cannot admit the additional alternating placement.

With five endpoints inside H at least one block repeats. With six, block counts form a two by two table with all row and column sums three. At least two blocks repeat.

This step requires endpoints together inside H. The nine external matches alone give nine distinct receivers.

# 24   Verification scope and next question

Lean compiles with Std. It proves the mixed-route exclusion, the inductive cover and matching lemma, weight bounds and rounding, two sets of pair and cell certificates, global deductions and the avoidance conclusions from the earlier star selection test.

The independent program enumerates cycle subsets and axis distance tables, repeats 231,984 pair tests and 27,216 cell tests, and checks matching and cover sizes on 4,096 small bipartite graphs.

The manuscript constructs the weighted records from a Moore graph, interprets actual matched endpoints and their counts, and supplies the incidence identities and earlier inputs. The accompanying proof map lists the Lean interfaces.

A lower bound on the joint placements of §23 is still needed. Neither coexistence of the four stars nor a Petersen-free graph has been ruled out.
