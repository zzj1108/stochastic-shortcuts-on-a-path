# Nineteen endpoint matches in the 19-core

*Study 896   ·   Fringe types and surviving assignments*

Zijia Zhang  ·  2027-01-02  ·  Working paper, not peer reviewed

Research, writing and formalization assisted by ChatGPT.

Suppose there exists a degree-57 diameter-two Moore graph without a Petersen subgraph. Fix a base edge and take the 19-core of the partner graph defined in §2.

If weighted area Dₑ is at least 87,125, some middle admits nineteen distinct endpoints assigned to nineteen distinct receivers. All senders and receivers belong to the 19-core. Including four additional stars yields 186 distinct rectangles.

At 87,808 the same base supports at least 74 such matchings with no repeated record. Even deleting any nine rectangles before recomputing the 19-core still leaves a matching and four stars.

With the extra global assumption D≥28C, at least 403 bases meet the first threshold. A global positive Petersen bound remains open.

# 02   Based rectangles

Fix an unoriented edge xy. Label rows and columns by the other neighbours of x and y. The unique common neighbour of a pair of labels is a cell. Diameter two and girth at least five give 56 by 56 distinct cells. Each cell has 55 grid neighbours, one per other row and column.

Choose cyclic orders on two supports. A rectangle requires adjacency to the simultaneous successor at every crossing. Identify simultaneous reversal and allow transposes. Write A for area and d for weight per cell.

```
type    35   45   46   55   56   66
A       15   20   24   25   30   36
d        3    2    2    2    2    2
```

Two rectangles are partners if they share a cell and differ in both their row sets and their column sets. Use rectangles as vertices and join partners.

Each cell is adjacent to its own two labels. Repetition of a row or column among other neighbours gives a square. The vertex count below exhausts the vertices outside the two endpoint neighbourhoods.

```
2 + 2 × 56 + 56² = 3,250
```

# 03   What survives peeling?

Repeatedly peel rectangles with fewer than nineteen partners. Let I be the remaining 19-core and F the ordered fringe. No subgraph of minimum degree nineteen can lose a first vertex, so the core is order independent and lies in the 18-core.

Study 895 guaranteed nineteen assignments in the 18-core and thirteen in the 19-core with a congestion test. We select directly in the 19-core. The same selection can thus be made in the 18-core and retained. The argument gives no such assurance for an arbitrary prior choice.

Each fringe vertex has at most eighteen partners in the core and later fringe combined. Sum Ad over all rectangles at the base for Dₑ, and sum over bases for D. Let C count based cells, including empty cells. For the full graph

```
C = 92,625 × 3,136 = 290,472,000
28C = 8,133,216,000 = 92,625 × 87,808
```

We use the peeling order to limit the number of payments. It assigns liabilities only. Fringe rectangles remain ineligible for the assignments of §5.

# 04   Edge owners and multiplicities

A rectangle owns its synchronous grid edges. Iterate the matching of the row pair of a directed grid edge on column labels to recover the column cycle. Exchange axes to recover the row cycle. Thus a grid edge has at most one owner.

Meeting rectangles cannot share an undirected axis step. Starting at a shared transverse label would repeat a grid edge. Each rectangle has exactly two synchronous directions at each cell.

By Study 887 §5 rectangles at a cell occupy different transpositions of the exterior permutation of its pentagon. A fixed point gives Petersen. At least three of the 55 labels lie outside transpositions.

For m core and n fringe rectangles at a cell we obtain

```
m+n ≤ 26          Dₑ ≤ 3 × 26 × 3,136 = 244,608
```

For the transposition at p(r,c) take predecessor row u, successor row v and successor column b. Move by two steps on the pentagon and transport between exterior neighbours by unique matchings. The route below results. Simultaneous reversal gives transport from u to v.

```
v → p(v,b) → b → p(r,b) → p(u,c) → u
```

# 05   Endpoints and receivers

Fix a middle z. Record (S,p,H) if core rectangle S owns zp and its core partner H contains p but avoids z. A receiver may share one coordinate with z.

Form a bipartite graph on endpoints p and receivers H. Unique ownership precludes repeated pairs p,H. The endpoints have distinct rows and columns. For a receiver of size a by b with a≤b write d(H) for its recorded degree.

```
d(H) ≤ a ≤ 6
```

Write s(z) for the matching number of this bipartite graph. Construct a separate graph for each middle at a base. A complete record is identified by its base, z, p and H. The base and grid edge zp determine S.

Each sender provides at most two endpoints. Nineteen matches require at least ten senders. Every sender contains z and every receiver avoids z, so these two classes are disjoint.

If both directions of one sender yield p and q at z, selecting them together requires different receivers. A receiver may occur in a later batch as explained in §18.

# 06   Cost of a mixed path

Two endpoints p,q already have the path p,z,q. A direct edge gives a triangle and another middle gives a square. If the two edges have distinct owners, a single rectangle cannot use the pair for its own synchronous two-step path either.

Call a pair with different owners mixed. Each sender has at most two endpoints. Among j endpoints the pairs of one owner are disjoint, giving a mixed count at least

```
P(j) = j(j−1)/2 − floor(j/2)
j       2   3   4   5    6    19
P(j)    0   2   4   8   12   162
```

At one base a pair cannot use two distinct middles. Mixed pairs may therefore be summed over middles. Across bases retain the base label.

For example, with nineteen endpoints and ten owners, nine owners have two each and one has a singleton. This gives exactly nine same-owner pairs. Each extra owner increases the mixed count by one.

# 07   Separating the three-by-five type

From now on split the fringe at a cell into c rectangles of type 35 and n of the other types, beside m core rectangles. Type 35 has weight three per cell, all others two.

```
m + c + n ≤ 26
```

Optimizing every fringe pair separately can treat every pair as crossing the split. Four fringe objects form six pairs but at most four cross the split. The example takes c=n=2.

Fixing c and n fixes both within-class counts and the cross count. Section 15 then handles unequal prices within a class.

# 08   Sorting the losses at an endpoint

At p take a core receiver H. Assign each other core nonpartner there one equal axis. On a tie choose the physical row axis for both rectangles. No three rectangles can share an axis set, since they would need six distinct neighbour labels.

Let u,v be assignment counts in H's local coordinates, each zero or one. Put t=u+v. As sender H has N=m−1−t partners. As receiver let ℓ count partner steps whose proposed middle lies inside H.

```
2u+ℓ ≤ a−3     2v+ℓ ≤ b−3     ℓ ≤ 2N
```

Each assignment uses two neighbour labels. An internal step uses both axes. Also ℓ≤2. Only type 66 needs proof. At the origin, using all residual rows 2,3,4 requires a derangement of these columns to avoid triangles or squares along synchronous paths. Both derangements have two adjacent neighbours, a triangle.

This bounds the number of losses. Their weights depend on which senders sustain them. Section 10 controls that variation by a common lower bound on denominators.

# 09   Receiver weights in the 19-core

Always read multiplicity m at endpoint p. In the 19-core when m≤7 give a record entering H weight

```
w = 1/max(a,m−1)
```

Records with the same endpoint may have different weights. A grid edge has at most m−1 receivers, so their weights sum to at most one. At a middle, H has at most a records and each weighs at most 1/a.

At m≥8 use the sender's partner count N and weight 1/max(6,N). Each edge still carries at most one unit, and each record weighs at most one sixth.

A single receiver may collect records from endpoints of both regimes. Both weights are at most 1/a, so their total is still at most one. This allows direct use of the endpoint matching.

All denominators lie between 3 and 25 since m≤26. A common denominator W turns each record into an integer mass. Each endpoint carries at most W in scaled units, each record at most W/3.

```
W = lcm(1,…,25) = 26,771,144,400
```

# 10   Valid mass at one cell

Aggregate at endpoint p. For m≤7 count by receiver H. Its N partners give two choices each, of which ℓ stay inside H. For m≥8 first count all candidate steps by sender, then deduct internal steps by receiver.

Every sender has at least m−3 partners. Each deduction in the second regime costs at most 1/max(6,m−3). Put

```
m ≤ 7      f = (2N−ℓ)/max(a,m−1)
m ≥ 8      f = 2N/max(6,N) − ℓ/max(6,m−3)
```

Total valid mass with endpoint p is at least the sum of f over core occurrences there. The two terms in the second line use different groupings and are used only after summing over the cell.

For example at m=8 a sender with five partners contributes 10/6 before deductions. A receiver with two internal losses incurs a deduction of at most 2/6.

# 11   Adjusting a triple by axis length

Apply a correction only for the 19-core at m=3. On the three rectangles join each assigned nonpartner pair, marking its physical axis and the length of that axis. Each physical axis contributes at most one edge. A pair is assigned only once.

Write e₆ for the number of incident assigned edges of length six and t for total assigned degree. Set

```
Z = 40,000 × e₆ × (2 [t=2] − 1)
```

If a length-six edge touches a degree-two vertex the other end has degree one. The two contributions cancel. Two degree-one ends give a negative sum. Length-five edges contribute nothing. Thus ΣZ≤0 on every triple. Set Z=0 elsewhere.

For example a path with marks five and six has corrections 0, 40,000 and −40,000 in order. Swapping local coordinates does not change a mark.

The correction only redistributes quota. Counting both ends of a physical axis together prevents a net increase. These are the core prices in the order of §12, omitting w,v,T which all vanish.

```
type      p₁      p₂      q₁      q₂       x       y       z
35          0       0       0       0       0       0       0
45     186720  186720       0   47939  938632       0       0
46     131396   34524       0  346873  243830       0       0
55      83334   83334  206297  107823       0       0       0
56     100310   66357   86047  167584       0       0       0
66     112841  112841       0       0       0       0       0
```

# 12   Three kinds of demand

The entry table in P896.lean uses the order of §2 for the six core types, followed by the fringe types. Index 0 means type 35. The fields are

```
w   v   p₁   p₂   q₁   q₂   x   y   z   T
```

Let τ be demand per shared cell. A core pair has zero demand. A core i with a fringe j uses Bᵢⱼ from the separate six-by-six table bridge. Its rows are core types and columns are fringe types.

For two nonzero fringe types add their w values. If exactly one has type 0 take the other's v. For two of type 0 take 2w₀=v₀.

Axis capacity consumed by core meetings covers J below. Write v₂ for assignments to the second axis to distinguish the price v. Minimize over the records of §8 to define quota Q, using zero at m≤1.

```
J = p₁(2u+ℓ)+p₂(2v₂+ℓ)+q₁u+q₂v₂
Q(m,i) = floor min (1,000,000 f + J + Z)
```

The cross prices B are given below.

```
I/F       35      45      46      55      56      66
35    469315  393777  370915  330104  399738  437448
45    890693  332486  297850  295630  316061  296691
46    503839  329886  300588  285307  322643  317938
55    552648  357469  330588  315307  357350  339823
56    445590  361234  354175  320563  373815  390023
66    500945  389130  384416  362866  406658  406658
```

# 13   Meetings involving the fringe

Suppose h rows and l columns are shared. In one receiver frame let e,g count the other's undirected axis steps within shared labels. Indicators α,β mark equal row and column sets. For the other's forward one- or two-step paths with both ends inside, count N by shortest cyclic distances in the receiver.

```
V = 2p₁le + 2p₂hg + hl(q₁α+q₂β)
    + xN₂₂ + yN₂₃ + zN₃₂
```

Use §12 to test every meeting involving the fringe against

```
τhl ≤ V₁+V₂+P
```

The earlier peeled fringe endpoint pays on a partner edge. P is the lesser T for two fringe vertices, or the unique fringe T for a mixed meeting. It is zero for nonpartners.

Enumerate distance tables of shared label pairs on each axis. Margins come from cycle subsets and common steps are excluded. For double steps use distance one at length three and count distance two twice at length four. See Study 892 §§9–11.

Fringe prices follow §12.

```
F        w       v      p₁      p₂      q₁      q₂       x   y   z        T
35  469315  938630       0  234658       0       0       0   0   0  1877263
45  191055  570064   25412  196889       0       0  301347   0   0  1883417
46  202842  546931   77617   81875       0   39093  203711   0   0  2322677
55  208014  599508  130194  130194   69719   69719       0   0   0  1985167
56  222388  580509  199870  111195       0       0   90489   0   0  2439954
66  184270  466435   92136   92136       0       0  222389   0   0  2439954
```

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

In a four-by-six the first axis has one choice at distance two, the second has two. This yields one unordered (2,2) pair per cell, exhausted by synchronous double steps. Distance three on the second axis offers just one choice, leaving half a (2,3) pair per cell.

# 15   Reducing a mixture to two choices

Fix m,c,n. Write Iᵢ and Fⱼ for the cost per core and fringe occurrence. F₀ refers to a fringe three-by-five. Clear denominators with 1,800. Q already includes a contribution from J.

```
λ = 677,046      g = 147,648
Iᵢ = λdᵢ + Hᵢ − Q(m,i)
Fⱼ = λdⱼ + Hⱼ + 18Tⱼ/Aⱼ
Y = c(c−1)w₀ + n((n−1)wⱼ+cvⱼ) + m(cBᵢ₀+nBᵢⱼ)
mIᵢ+cF₀+nFⱼ+g+2,000,000 min(m,9) ≤ 28λ + Y
```

First hold the entire fringe fixed. After deducting demands, all core terms can be replaced by the same worst i. Each nonzero fringe term now deducts (n−1)wⱼ+cvⱼ+mBᵢⱼ. These can all use the same worst j. Empty classes contribute zero. This order respects the joint prices.

All 131,544 tests with m+c+n≤26 pass, including a redundant j=0. The least slack is zero.

For the four fringe rectangles of §7 the actual demand is shown below. The four cross pairs are priced individually and each within-class pair is counted once.

```
938,630 + 2(580,509+466,435) + 222,388 + 184,270
     = 3,439,176
```

# 16   Transferring mass to middles

Sum §15 over cells. Regroup actual demands Y by meetings, once per shared cell. Sections 13–14 bound their total by the axis and path budget minus ΣJ plus fringe payments. Each fringe rectangle pays at most eighteen times.

```
λD + gC + 2,000,000 Σ min(m,9) + Σ J
     ≤ 28λC + Σ Q
```

By §§10–12 the quota sum is at most one million times total mass plus ΣJ. Regroup the same records by middle z with mass F(z). The m(z) core rectangles there supply two edges each, with at most one unit per edge.

```
F(z) ≤ 2m(z)      r(z) = max(0,F(z)−18)
F(z) ≤ 2 min(m(z),9) + r(z)
A* = λ(D−28C) + gC ≤ 1,000,000 Σ r(z)
```

Endpoints and middles range over the same cells, so the truncated terms cancel. A* denotes required surplus, separate from rectangle area A.

# 17   Selection inside the 19-core

If no middle at the base has F(z)>18, §16 gives

```
Dₑ ≤ floor(3,136(28λ−g)/λ) = 87,124
```

For Dₑ≥87,125 choose a middle with F(z)>18. In a vertex cover each endpoint or receiver accounts for at most one unit by §9. Every cover therefore has at least nineteen vertices. Bipartite matching and cover duality gives a matching of nineteen endpoints to nineteen receivers.

At least ten senders and 162 mixed endpoint pairs are involved. The selection also lies in the 18-core. Both levels in the diagram use the same records.

# 18   Record deletion and repeated selection

Fix rectangles and core. A record deletion removes one edge of one middle's bipartite graph. Each weighs at most one third. Removing fewer than 3r(z) records at z leaves mass above eighteen and hence another matching of size nineteen.

At every step choose exactly nineteen records and delete only those. Before choice k, exactly 19(k−1) are gone. The local number of batches K(z) we can take and a lower bound on the number H of records needed to hit all size-nineteen matchings are

```
K(z) = ceil(3r(z)/19)       H ≥ Σ ceil(3r(z))
Σ K(z) ≥ ceil(3A*/19,000,000)
H ≥ ceil(3A*/1,000,000)
```

Different batches may share endpoints, rectangles or middles but no complete record. Within a batch all nineteen endpoints and all nineteen receivers are distinct.

At the first threshold A*=601,710. One arbitrary record deletion still leaves a batch, possibly at another middle.

# 19   Counting middles and mixed pairs

Let B count middles with F(z)>18. Let M sum mixed pairs among all eligible endpoints at each middle. As each endpoint has at most one unit of mass, at least 2h−1 endpoints occur, where

```
h = ceil(F(z)/2) ≤ m(z) ≤ 26
X = Σ max(0,h−9)         A* ≤ 2,000,000 X
X ≤ 17B                  M ≥ 64X
```

For the last bound compare P(2h−1) of §6 with 64(h−9) for h from 10 to 26. Each qualifying middle also gives at least 162 pairs individually.

For Dₑ≥87,808 we have A* at least 463,024,128, giving

```
X ≥ 232      B ≥ 14      M ≥ 14,848
H ≥ 1,390    Σ K(z) ≥ 74
```

If all matching numbers are at most nineteen, duality gives F(z)≤19 and r(z)≤1. We then need at least 464 qualifying middles. Otherwise one middle admits twenty matches.

# 20   Removing rectangles before peeling

Deleting a rectangle can remove many records and trigger further peeling. Apply §§3–17 afresh to the remaining rectangle family.

Unique edge use, axis limits and short-route capacities are inherited by subfamilies. The new peeling order still gives at most eighteen fringe payments. For x distinct deletions the area D′ before the new peeling satisfies

```
D′ ≥ Dₑ − 72x
Dₑ > 87,124 + 72x  ⇒  D′ ≥ 87,125
```

The loss bound counts only deliberate deletions. Cascading removals enter the new fringe accounts, with no limit needed on cascade length. The recomputed 19-core is contained in the original one.

```
87,773 − 9 × 72 = 87,125
```

At 87,773 no set of nine rectangles cuts off every choice. The new middle may depend on the deleted set.

Order matters here. First delete and then take the core. For the stars in the next section, first fix the core and then avoid previously used rectangles.

# 21   Extending a matching by four stars

Reserve one size-nineteen matching. Its senders and receivers occupy x rectangles with 29≤x≤38. Fix the 19-core at this point. By Study 892 §§19–20 one can select a star from the unused core rectangles after y exclusions under the following conditions.

```
leaves ≤ 44     Dₑ > 80,077 + 72y
leaves ≤ 39     Dₑ > 76,604 + 72y
```

Take four stars in sequence excluding all prior selections. The table gives leaf counts, occupancy before the fourth choice and final size. Stars need not be induced.

```
Dₑ ≥      leaves in order        y₄    total
87,125    65−x   39   39   39    146    186
87,621    72−x   39   39   39    153    193
87,765    73−x   40   39   39    155    195
```

For example the last row uses y=74 on the second choice and y=155 on the fourth. All rectangles are distinct, though cells can overlap. After the nine removals of §20 the first row applies to the residual family with D′ in place of Dₑ.

# 22   From one base to the whole graph

Here assume in addition D≥28C. At least one base then has Dₑ≥87,808. Let b(U) count bases above U. The single-base ceiling gives

```
D ≤ 92,625 U + (244,608−U)b(U)
U            87,124   87,620   87,764   87,772
b(U) ≥          403      111       26       22
```

The base sets are nested and cannot be added. At least 403 bases allow the 186-rectangle selection of §21. At least 22 still allow it after any nine deletions.

Apply §§18–19 to the whole graph, keeping base labels. Round after summation.

```
A* ≥ 42,887,609,856,000
X ≥ 21,443,805         B ≥ 1,261,401
M ≥ 1,372,403,520      H ≥ 128,662,830
Σ K(z) ≥ 6,771,728
```

Batch counts do not imply the same number of rectangle-disjoint selections.

# 23   Below the global area target

Use Study 886 §13 and Study 887 §§19–20. Match around the three branches of a claw. A cycle of period k contributes 3k positions. R counts positions of period at least seven. L is five times the total number of labels outside transpositions in the exterior permutations of pentagons.

Write E for the nonnegative correction retained there and Δ for excess above the minimum.

```
Δ = L − 871,416,000 ≥ 0
168C + E ≤ 6D + 16R + 54Δ
```

If R=Δ=0 the hypothesis in §22 follows. Even without D≥28C, failure of all bases to admit a size-nineteen matching in the 19-core forces D≤92,625 × 87,124 and therefore

```
16R + 54Δ ≥ 380,133,000 + E
```

This quantifies the cost of avoiding the local structure. The high-cost case and the structure itself are both still possible under these estimates.

To force a Petersen copy along this route, one would need to control area losses when R and Δ are large and show the joint selections in the high-area branch cannot embed in the host.

# 24   Verification and the open step

P896.lean imports only Std. It checks the integer certificate, triple correction, mixed-type sums, matching and cover duality, successive record removal and star selection orders. Record weights use common denominator 26,771,144,400. Optimization only finds prices and is unnecessary for replay.

The text supplies the construction from the graph, incidence and capacity accounting, availability of stars and earlier global inequality. Lean proves implications from explicit data conditions. Formalization all the way from the host graph axioms remains incomplete.

The independent checker tests 115,992 meeting profiles, 131,544 cell inequalities and 162 quotas. It also checks 18,564 mixed multisets of size up to six.

The next issue is how often one rectangle can recur across batches and whether shared receivers exhaust mixed-pair capacity. Four-star coexistence and the zero-Petersen case remain open.
