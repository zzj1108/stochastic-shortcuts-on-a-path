# Two rectangle-disjoint matchings of size 19

*Study 897   ·   Distinct middles in the 19-core*

Zijia Zhang  ·  2027-01-02  ·  Working paper, not peer reviewed

Research, writing and formalization assisted by ChatGPT.

Suppose a degree-57 Moore graph of diameter two exists without a Petersen subgraph. At one base edge use the six rectangle types and partner graph of Study 896.

At weighted area Dₑ of at least 87,538 the 19-core admits two matchings. Each assigns nineteen distinct endpoints of a single middle to nineteen distinct receivers. The middles differ. No sender or receiver of one matching occurs in either role in the other. Any first matching of this size extends to such a pair.

With the additional global hypothesis D≥28C at least 160 bases admit the two matchings and four further stars each, using 191 distinct rectangles per base.

Rectangles may share cells. Neither four-star coexistence nor the zero-Petersen case is excluded.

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

Study 896 gives several matchings without repeated records at a high-area base. Different records can use the same rectangle. Here every rectangle in the first batch must be absent from the second.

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

We also split the core. Let x count type 35 among the m core rectangles. Section 11 builds a second weight system on those x rectangles to test for concentration of type 35.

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

# 11   A second count on type 35 alone

Take the type 35 rectangles already in the 19-core, without peeling that subfamily. At endpoint p each such sender has at least x−2 partners among the x−1 others. A three-label axis cannot repeat and a five-label axis repeats at most once. Transposes are allowed.

On the short axis of a receiver its own two directions exhaust the two other labels. Every step by another sender leaves that axis. Both directions to each type 35 partner are therefore valid.

With t such partners use weight 1/max(3,t). Each grid edge carries at most one unit. A receiver at a middle has at most three contacts, also totaling at most one. The second mass at endpoint p is at least

```
G(x) = 2x min(3,max(0,x−2))/3
x           0    1    2    3     4     5    10
G(x)        0    0    0    2    16/3   10   20
```

From x=5 onward both directions of every such sender contribute a full unit each.

For x=4 every sender has at least two such partners. Each of its two edges contributes at least 2/3, giving 16/3 in total. This count reuses records from §9. Section 17 handles the overlap.

# 12   Three kinds of demand

The entry table in P897.lean uses the order of §2 for the six core types, followed by the fringe types. Index 0 means type 35. The fields are

```
w   v   p₁   p₂   q₁   q₂   x   y   z   T
```

Let τ be demand per shared cell. A core pair has zero demand. A core i with a fringe j uses Bᵢⱼ from the separate six-by-six table bridge. Its rows are core types and columns are fringe types.

For two nonzero fringe types add their w values. If exactly one has type 0 take the other's v. For two of type 0 take 2w₀=v₀.

See §14 for the reserved axis charge J. These core columns contain all possibly nonzero prices. The fields w,v,T,y,z vanish.

```
I         p₁       p₂       q₁       q₂         x
35          0        0        0     7597         0
45          0        0        0        0  20000000
46          0     2147        0   130563  20000000
55     114684    51984        0    91251         0
56     110560    56108    17905    38115         0
66      83334    83334        0        0     30553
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
F        w       v      p₁      p₂      q₁      q₂         x        y        z        T
35  512484 1024968       0  256243       0  141503        0        0        0  2049939
45  187156  659910   39950   59925       0  285863 20000000        0        0  1684524
46  171208  571187   77717   77717       0   15777 20000000        0        0  1973887
55  228884  718146  223821  223821       0       0    71945        0        0  1905361
56  209583  638172  172932  129699   92577       0    74240        0        0  2257501
66  233973  660031  150641  150641       0       0   136115   134615   134615  2807688
```

# 14   Releasing capacity at fringe-free cells

A receiving cell has a−3 and b−3 internal neighbour slots and at most one equal set per axis.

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
```

Charge half of each path in V at each endpoint. Translation preserves distances and own routes, so these capacities hold at each cell. In a core receiver any axis or path cost in V involving the fringe lands only at cells with a fringe occurrence. The position of the path middle is irrelevant.

If n+c=0 reserve J=floor Hᵢ. Otherwise use only the axis cost already occupied by core occurrences in §8, unavailable to the fringe. Write v₂ for assignments on the second axis.

```
J = p₁(2u+ℓ)+p₂(2v₂+ℓ)+q₁u+q₂v₂     (n+c>0)
Σ V + Σ J ≤ Σ A Hᵢ
```

# 15   Cross prices and the two systems

Rows in B are core types and columns are fringe types.

```
I/F       35      45      46      55      56      66
35    661582  413308  397289  455236  446035  590170
45    334306  225529  218386  251976  270487  412801
46    382802  254807  247172  283226  301468  408334
55    447086  286057  273703  318465  332421  436736
56    453870  293071  280749  326481  340641  444957
66    480545  336309  328981  371766  376250  467947
```

Minimize over the integer data in §8 with f from §10 and J from §14. At a fringe-free cell even m=1 allows release of the integer capacity.

```
Qᵢ = floor min (1,000,000 f + J)
μ = 292,683      λ = 862,481      g = 826,987
```

Give each core occurrence a number r. Use r₀ for type 35 and r₁ otherwise, depending only on m and the group of §16. Let R be their sum at one cell.

```
R = xr₀ + (m−x)r₁
R + μ min(2x,18) ≤ 1,000,000 m + μG(x)
```

This spreads the second system's loss over the two core classes while keeping the cell test linear in type counts within each class.

# 16   Reproducible cell certificate

Read r₀,r₁ at m,k in coeff in P897.lean. Use k=0 without fringe and k=1 with fringe except at m=9, where k=1+min(2,c). Nine senders can supply exactly eighteen endpoints.

```
m=9        k=0      k=1      k=2      k=3
r₀       996076   999997   975573   897467
r₁       806834   804874   817086   856139
```

Take core type i and nonzero fringe type j. Index 0 denotes type 35.

```
Iᵢ = λdᵢ + Hᵢ − Qᵢ − rᵢ      Fⱼ = λdⱼ + Hⱼ + 18Tⱼ/Aⱼ
Y = c(c−1)w₀ + n((n−1)wⱼ+cvⱼ) + m(cBᵢ₀+nBᵢⱼ)
mIᵢ+cF₀+nFⱼ+g+1,000,000(m+min(2m,18)) ≤ 28λ+Y
```

Use the appropriate r from §15. Fix the fringe first. After deducting demands every core term can use the same worst i. Each nonzero fringe term then deducts (n−1)wⱼ+cvⱼ+mBᵢⱼ, so one worst j suffices. Empty classes contribute zero.

All 109,620 tests pass, with least slack 3/4 before clearing denominators.

# 17   Combining the two counts

Regroup actual demands Y by common cells. Each fringe rectangle pays for at most eighteen partner edges. Cancel the capacities by §§13–14 and sum to obtain

```
A* = λ(D−28C)+gC      N = 1,000,000
A* + N Σ(m+min(2m,18)) + Σ J ≤ Σ Q + Σ R
```

Let F(z),F₂(z) be the two masses at middle z from §§9 and 11. Summing by endpoint then regrouping by middle gives ΣQ≤NΣF+ΣJ and ΣG≤ΣF₂. Apply the bound on R in §15.

```
A* ≤ N Σ(F−min(2m,18)) + μ Σ(F₂−min(2x,18))
F ≤ 2m        F₂ ≤ 2x        L = max(F,F₂)
A* ≤ (N+μ) Σ max(0,L−18)
```

The last step is pointwise. A mass at most eighteen has a nonpositive difference. A larger mass contributes at most L−18. Use only the heavier system at each middle, counting a record there at most once.

If no middle has L>18, a single base satisfies

```
Dₑ ≤ floor(3,136(28λ−g)/λ) = 84,801
```

# 18   From mass to matchings

Use the heavier system at each middle. Each vertex on either side carries at most one unit, so every vertex cover has size at least L. By bipartite matching and cover duality, L>18 gives nineteen matched edges, called a batch.

Let B count middles with L>18 and M count mixed pairs among all eligible endpoints. There are at least 2h−1 endpoints and at most 26 senders at each middle. Apply §6 for h from 10 through 26.

```
h = ceil(L/2)       X = Σ max(0,h−9)
A* ≤ 2(N+μ)X        X ≤ 17B        M ≥ 64X
```

Let H be the minimum record deletions hitting all batches in the fixed core. Each record weighs at most a third. Removing fewer than 3(L−18) records at a middle leaves a batch there. Repeatedly choose a batch and remove its nineteen records. Let K be the guaranteed count.

```
H ≥ ceil(3A*/(N+μ))
K = Σ ceil(3 max(0,L−18)/19) ≥ ceil(3A*/(19(N+μ)))
```

Each batch uses one middle. Batches in this count share no record but may share rectangles.

# 19   Repeeling after arbitrary deletions

Delete any q rectangles and recompute the 19-core in the residual partner graph. Cell and path restrictions persist. Cascading removals enter the new fringe, with at most eighteen payments per vertex. The cascade incurs no further area charge.

```
D′ ≥ Dₑ − 72q
Dₑ ≥ 84,802 + 72q  ⇒  D′ ≥ 84,802
```

D′ is taken after the deliberate deletions and before fresh peeling. The new core lies inside the original core. Sections 17–18 give a batch avoiding all deleted rectangles.

At 87,754 one may first delete any 41 rectangles. The area threshold 87,125 of Study 896 only guaranteed nine prior deletions by this method at 87,808.

```
87,754 − 41 × 72 = 84,802
87,538 − 38 × 72 = 84,802
```

A batch uses at most 38 rectangles. This already gives a rectangle-disjoint second batch. It remains to separate the middles.

# 20   Forcing a different middle

Choose any first batch from the full record graph of the original core. Of the a rectangles through its middle z, let o be its senders. All nineteen receivers avoid z.

```
10 ≤ o ≤ 19       o ≤ a ≤ 26
```

Delete the entire batch and all but at most nine remaining rectangles through z. The number deleted is

```
19 + o + max(0,a−o−9) = 19 + max(o,a−9) ≤ 38
```

Thus Dₑ≥87,538 ensures another batch after repeeling. Middle z has at most eighteen available endpoints, forcing the second batch elsewhere. The illustration takes a=26 and o=10.

# 21   Two batches and four more stars

Let y count the different senders and receivers of both batches, so 58≤y≤76. Extra exclusions in §20 were temporary. Return to the original 19-core and exclude only rectangles actually used by the two batches.

By Study 892 §§19–20 the following conditions suffice to select a further disjoint star after u exclusions.

```
leaves ≤ 44     Dₑ > 80,077 + 72u
leaves ≤ 39     Dₑ > 76,604 + 72u
```

Exclude all previous choices at every step. Leaves may be adjacent.

```
Dₑ ≥     leaves in order           total
87,538   100−y   24   24   39      191
87,765   101−y   26   25   39      195
```

Occupancy after the first three steps is 101, 126, 151 in the first row and 102, 129, 155 in the second. The final star needs area strictly above 87,476 and 87,764 respectively.

At Dₑ≥87,754 one may first delete any three rectangles and apply the first row to the residual family, whose area is at least 87,538.

# 22   Extensions at a single base

At Dₑ≥87,808 we have A*≥2,593,431,232 by §17. Rounding gives the first row. For any first batch apply the at most 38 exclusions in §20, leaving area at least 85,072. Recompute to obtain the second row.

```
area ≥       X      B       M        H      K
87,808    1,004    60    64,256    6,019   317
85,072       91     6     5,824      543    29
```

These are lower bounds. Every first batch admits at least 29 record-disjoint alternatives for the second batch. At least six new middles are available. Each alternative avoids the first batch's rectangles. Different alternatives can share rectangles.

Start with 317 first batches and pair each with 29 second batches. An unordered pair occurs at most twice, giving at least 4,597 pairs. Batches are identified by their sets of records. The unions of rectangles need not all differ.

If all matching numbers are at most nineteen, duality gives L≤19 and at least 2,007 qualifying middles are necessary. Otherwise one middle admits twenty matches.

# 23   Global scope and the low-area case

Assume additionally D≥28C. Let b(U) count bases with Dₑ>U. The per-base ceiling in §4 gives

```
D ≤ 92,625 U + (244,608−U)b(U)
U         84,801   87,537   87,753   87,764
b(U) ≥     1,743      160       33       26
```

At least 160 bases admit both batches and four stars each. The sets are nested and their counts cannot be added. Globally there are at least 5,465,527 qualifying based middles and 29,341,248 record-disjoint batches.

Without the area assumption use Study 886 §13 and Study 887 §§19–20. R₇ counts claw positions of period at least seven, Δ is five times the number of exterior pentagon labels outside transpositions less 871,416,000, and E is the earlier nonnegative correction.

```
168C + E ≤ 6D + 16R₇ + 54Δ
```

The area condition follows when R₇=Δ=0. If even a single batch is absent everywhere, D≤92,625 × 84,801 and necessarily

```
16R₇ + 54Δ ≥ 1,671,140,250 + E
```

# 24   Verification scope and next question

P897.lean imports only Std. It checks prices, the cell certificate, combination of the two mass systems, matching-cover duality, record deletion and the construction forcing a change of middle. Optimization only discovers prices. Replay uses integer certificates.

The manuscript and preceding studies explain the grid and records, incidence and capacity accounting, decoding residual matchings into rectangles, prior star availability and the global input. Lean derives the conclusions from explicit data conditions. The final unordered-pair count in §22 is a written double count.

Independent checks cover 115,992 meetings, 109,620 cell tests, 324 quotas and 125 sender-count cases.

The two batches need not share any rectangles. The next issue is to constrain mixed paths at shared cells or lower the area needed to avoid two batches at once. We have yet to rule out the four stars in a Moore graph or prove a global positive lower bound for Petersen copies.
