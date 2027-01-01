# Four stars at one base inside the 19-core

*Study 892   ·   Short paths shared by closed rectangles*

Zijia Zhang  ·  2027-01-02  ·  Working paper, not peer reviewed

Research, writing and formalization assisted by ChatGPT.

Assume a degree-57 Moore graph of diameter two with no Petersen subgraph. Use the partner graph of the six rectangle types in Study 887. If weighted area D is at least 28 times the based cell count C, at least 101 base edges have the following property.

In the ordinary 19-core at that base one can select four vertex-disjoint stars in order. Every eligible choice at each stage extends to the next.

```
leaves       54    49    44    39
vertices     55    50    45    40     total 190
```

The 190 different rectangles may share cells of the host. A second selection starts in the deeper 24-core.

We charge two-step returns through external matchings to a common set of endpoint pairs. This conditional result leaves the global positive Petersen bound open.

# 02   Bases, rectangles and partners

Fix an unoriented edge xy. The other neighbours of x and y are row and column labels respectively. A row r and column c have a unique common neighbour p(r,c), called a cell. The triangle and square exclusions make cells distinct and separate them from labels and endpoints.

```
2 + 112 + 56² = 3,250
```

A rectangle has a cyclic order on each of its two label sets. At every crossing require adjacency to the simultaneous successor. Reversing both cycles gives the same object. Allow transposes. Write A for area and d for weight per cell.

```
type    35    45    46    55    56    66
A       15    20    24    25    30    36
d        3     2     2     2     2     2
```

Use rectangles as vertices. Partners have the same base, a common cell, different row sets and different column sets. Join partners. Stars need not be induced, so leaves can be adjacent.

# 03   The area hypothesis

Sum Ad over rectangles at base e to obtain Dₑ. Let D be the sum over bases. Occurrences of a host vertex at different bases count separately.

```
C = 92,625 × 3,136 = 290,472,000
28C = 8,133,216,000 = 92,625 × 87,808
```

Match children around the three branches of each claw. A k-cycle contributes 3k positions. R counts positions of period at least seven. For each pentagon multiply the number of exterior positions outside transpositions by five and sum to obtain L.

Study 886 §§13–14 and Study 887 §§19–20 supply the following inequality with their nonnegative correction E.

```
K = 16R + 54(L−871,416,000) − E
168C ≤ 6D + K
```

At the pentagon minimum with R=0, K≤0 and D≥28C. We invoke this area condition only for the numerical lower bounds.

# 04   Matchings and cell multiplicity

The 55 remaining neighbours of a cell occur once in each other row and column. Repetition would give a short cycle through a label. Each pair of rows and each pair of columns therefore carries a perfect matching.

Given a directed grid edge, iterating its row matching recovers the column cycle. The column matching recovers the row cycle. Distinct rectangles cannot share an edge. If two meeting rectangles shared an unoriented row step, starting at a common column would repeat a grid edge. Columns work identically.

Apply the exterior matchings of Study 887 §5. Each rectangle at a cell supplies a distinct transposition on the 55 exterior labels of its pentagon. A fixed point would close a Petersen copy. Since 55 is odd, at least three labels lie outside transpositions.

```
m ≤ (55−3)/2 = 26      Dₑ ≤ 3 × 26 × 3,136 = 244,608
```

# 05   Three simultaneous constraints

Fix a receiving rectangle H. Call each other rectangle G meeting H a sender. Sum each of the following quantities over all senders at this base, even when they are not mutual partners.

First, at a cell of H an axis of length n has n−3 internal neighbour labels available. Remove the current label and the two neighbours used by H. By §4 different senders use different labels.

Second, at a cell at most one sender per axis has exactly the same axis set as H. Three rectangles together would need six neighbour labels, exceeding n−1.

Third, a pair of distinct cells of H admits at most one path of length one or two. Both endpoints must be in H. The middle may be outside. This forces different rectangles to compete for the same endpoints.

# 06   Why external middle vertices count

In each sender take paths advancing one or two steps simultaneously on both axes. Keep those with endpoints in H, using unordered pairs. Include the routes of H itself.

Within one rectangle the simultaneous period is the least common multiple of the dimensions, at least five in every type. Coincidence with the same orientation requires the same step and start. Reverse coincidence would force the period to divide a sum of at most four.

Across rectangles a direct edge and a two-step path with the same endpoints form a triangle. Two distinct middle vertices give a square. Equal middle vertices repeat a grid edge, contradicting §4.

Thus the endpoints suffice. Changing an external middle vertex cannot avoid this conflict. The conclusion holds for every restricted family.

# 07   One more sender per alternating block

On a 6 by 6 receiver take alternating triples of rows and columns. Its nine-cell block has 18 unordered pairs at cyclic distance two on both axes. The receiver uses nine by its own two-step paths.

A 6 by 6 sender using these same triples alternately on both axes needs nine more pairs. At most one such sender fits in the block, hence at most four across the four blocks.

Neither side has a one-step axis edge on the intersection. Counting internal neighbour labels alone misses this restriction. Solid and dashed lines show the two families of endpoint pairs.

# 08   Residual capacity in three distance classes

Measure cyclic distance in the receiver by the shorter direction. On an axis of length n, let δ(n,r) count labels at distance r from one label. It is zero beyond a half turn, one at a half turn, and two for smaller positive distances.

For an a by b receiver the number of pairs of class (r,c) divided by area is as follows. The divisor two accounts for unordered pairs.

```
δ(a,r) δ(b,c) / 2
```

Subtract the receiver's paths. We use only classes 22, 23 and 32 for (2,2), (2,3) and (3,2). The residual capacities per cell are

```
type    35   45   46   55   56   66
22       0    0    0    1    1    1
23       0    0   1/2   0    1    1
32       0    0    0    0    0    1
```

For instance a 4 by 6 uses all 24 pairs of class 22. Even one such path from a sender is forbidden.

# 09   Distance tables on one axis

Suppose axes of lengths n and m share h labels. Classify unordered pairs of common labels by their two cyclic distances. Use the first cycle for rows of the table and the second for columns. Distances are at most three. Section 4 forces the top left zero.

```
       1    2    3     sum
1      0    x    A      u₁
2      y    z    B      u₂
3      C    D    E      u₃
sum   v₁   v₂   v₃
```

Fix the margins u and v and enumerate x, y and z. The remaining entries follow from the row and column sums and must be nonnegative. The last column sum follows from equality of totals. Letters inside the table are local.

```
A=u₁−x     B=u₂−y−z     C=v₁−y
D=v₂−x−z   E=u₃−C−D
```

Retain all nonnegative tables, even if some cannot arise from two actual cycles. This enlarges the test domain.

# 10   Reconstructing the margins

Choose h positions on an n-cycle. Count pairs at distances one, two and three. Each three-digit word below is one vector. Commas separate alternatives. Thus 210 means two pairs at distance one, one at distance two and none at distance three.

```
n   h=1     h=2           h=3
3   000     100           300
4   000     010,100       210
5   000     010,100       120,210
6   000     001,010,100   030,111,210
n   h=4           h=5     h=6
4   420
5   330           550
6   222,231,321   442     663
```

For a hand check it suffices to go up to half size. The complement count at distance r equals the full count minus hδ(n,r) plus the chosen count. Triples on a six-cycle have successive gap types 114, 123 or 222.

# 11   From a table to a route count

With the first cycle sending, use four numbers (e,f,g,j). The first two count forward one-step starts whose two labels are common and whose receiver distances are two and three. The last two count forward two-step starts in the same classes.

```
(e,f) = (x,A)
n=3       (g,j) = (x,A)
n=4       (g,j) = (2z,2B)
n=5,6     (g,j) = (z,B)
```

Two steps on a triangle reverse a single step. Each opposite pair on a four-cycle has two starts. Transpose the table to reverse the roles.

Use subscripts 1 and 2 for row and column. For each simultaneous step length the two starts can be chosen independently. Section 6 rules out division by two here.

```
N₂₂ = e₁e₂ + g₁g₂
N₂₃ = e₁f₂ + g₁j₂
N₃₂ = f₁e₂ + j₁g₂
```

# 12   Keep the original core fixed

At each base remove vertices of current degree less than k until none remain. Let I be the ordinary k-core and F the fringe in removal order. Each fringe vertex has at most k−1 later neighbours, counting all its core neighbours.

No induced subgraph of minimum degree at least k can lose its first vertex. This proves order independence and puts the 24-core inside the 19-core.

Delete any set X. Keep the original colours and relative fringe order. Later degrees can only fall. We test whether all remaining original core vertices can have degree at most b among themselves.

Study 891 separately controlled a subgraph of minimum degree ten and the ordinary 19-core. This construction puts the high-degree centre and every leaf in the same specified ordinary core.

# 13   Charges to one receiver

For each type and colour use nine nonnegative integers w,p,r,q,s,X,Y,Z,T. Here X,Y,Z are path prices. Give each rectangle a fixed local frame with the shorter axis first. For squares choose either frame and keep it fixed.

Let the receiver share h rows and l columns with the sender. Write α and β for equality of the respective supports. Each of the sender's e₁+f₁ internal steps on the first axis uses an internal neighbour label at both ends in each of l common columns. Likewise for columns.

```
J = 2pk₁ + 2rk₂ + hl(qα+sβ)
    + XN₂₂ + YN₂₃ + ZN₃₂
k₁ = l(e₁+f₁)       k₂ = h(e₂+f₂)
```

If local frames are exchanged, swap axes before charging the second receiver. Compute J in both directions for every meeting.

# 14   Who pays for a partner edge?

There is no extra fee for a meeting of nonpartners. If both partners are in the original core, each pays its own T. Otherwise the earlier fringe endpoint pays. To make the test independent of the fringe order, use the smaller T for two fringe partners.

```
I,I    T₁+T₂       I,F    T₂
F,I    T₁          F,F    min(T₁,T₂)
```

Write P for this available payment. For each meeting we check

```
(w₁+w₂)hl ≤ J₁+J₂+P
```

If the remaining original core has maximum degree at most b, the sum of P is bounded by bT per core rectangle and (k−1)T per fringe rectangle. A core to fringe edge consumes no internal degree allowance of the core.

# 15   Pairwise integer certificates

Each certificate has twelve rows, first core then fringe, in the type order of §2 within each colour. The complete integers are in entry in P892.lean. Linear programming guided the search. We check integers. The first core row for type 66 is

```
w        p       r      q   s
168062   84032   84032  0   0
X        Y       Z      T
58586    50891   50891  1008375
```

Sort rectangles by type index and allow the second frame to swap axes. On each axis enumerate the nonnegative tables of §9. Combine the axes and test four colourings. Use both orientations whenever the two local frames require it.

Lean first tries at least max(0,2h−n) internal steps and zero path charges. Each omitted label destroys at most two steps. When this fails it tests the distance tables. The independent program always uses full tables.

# 16   Charging capacity per cell

Sum J over all senders for an a by b receiver. Let c denote the residual capacities per unit area in §8. Section 5 bounds the total by A H with A=ab and

```
H = (a−3)p + (b−3)r + q + s
    + c₂₂ X + c₂₃ Y + c₃₂ Z
```

H is an average allowance across the rectangle. Individual cells need not bear equal route loads. The charges may be added because each category has its own valid capacity bound.

Let t be b₀ for a core vertex and k−1 for a fringe vertex. Here b₀ denotes the tested degree cap, distinguished from the number of columns. Put λ=1,000,000. Given B, for every type, colour and m from zero to 26 check

```
m(λd + H + tT/A) ≤ m(m−1)w + B
```

Multiplication by 1,800 clears every denominator.

# 17   A meeting that needs the route fees

Use the first certificate and two core rectangles of type 66. On each axis both cycles alternate through three common labels. Internal step and equal-set charges vanish. The two are partners.

```
demand    18 × 168,062   = 3,025,116
edges      2 × 1,008,375 = 2,016,750
paths     18 × 58,586    = 1,054,548
```

The deficit of 1,008,366 is covered by nine routes in each direction. Each receiver can accommodate only four such charges of nine pairs. This is why we pool payments by receiver.

Each box below represents nine available pairs. A fifth such request exceeds the pool.

# 18   Double counting after restriction

At a nonempty cell sum the inequality of §16 over its m rectangles and divide by m. An empty cell only needs B≥0. Now sum over the 3,136 cells of a base. Write D′ for the remaining weighted area.

```
λD′ + Σ(AH+tT) ≤ 3,136B + Σ (w₁+w₂)hl
```

The left sum is over remaining rectangles. The last sum is over unordered meetings. At each occurrence a rectangle has m−1 other rectangles there, so every shared cell contributes exactly the sum of the two weights w.

Insert §14 for each pair. The capacities of §16 absorb all J. If the remaining original core has maximum degree at most b₀, the degree allowances absorb all P. Cancel common terms.

```
D′ ≤ U = floor(3,136B / 1,000,000)
```

This works after any deletion subject to the tested degree cap on the surviving original core.

# 19   Six thresholds and hitting sets

Here k is the original core level and l the desired leaf count. The degree cap tested is l−1. Indices follow Lean. For Dₑ≥87,808 the last column bounds the number of rectangles needed to meet every l-leaf star in that core.

```
id     k    l        B         U       hit
 0    19   54   27,720,926   86,932     13
 1    19   50   26,788,978   84,010     53
 2    19   44   25,534,803   80,077    108
 3    24   47   27,826,788   87,264      8
 4    19   49   26,586,916   83,376     62
 5    19   39   24,427,380   76,604    156
```

Deleting a rectangle costs at most 72. If removing x rectangles kills every target star, the surviving original core has the tested degree cap. Thus

```
Dₑ ≤ U + 72x
```

All eligible centres form a hitting set, giving the same lower bound for distinct centres.

# 20   Four selections in order

If Dₑ>87,637 take any 54-leaf star in the original 19-core. Delete its centre and chosen leaves. At each step exclude only used rectangles. Retain the remaining original core vertices even if their degrees have fallen below 19.

```
leaves     removed     U + 72 × removed
  54           0             86,932
  49          55             87,336
  44         105             87,637
  39         150             87,404
```

Section 19 guarantees every step. The third is tightest. All 190 rectangles belong to the original 19-core.

When Dₑ>87,682 one can also choose 50, 50, 44, 39. Apply row 1 twice, then rows 2 and 5. This uses 187 rectangles.

Edges between leaves are allowed. The supports in the host may overlap.

# 21   Starting in the 24-core

If Dₑ>87,466 start with a 47-leaf star in the original 24-core and then choose three stars in the original 19-core. Both cores are determined before any deletion.

```
core   leaves   removed     U + 72 × removed
 24      47         0            87,264
 19      50        48            87,466
 19      44        99            87,205
 19      39       144            86,972
```

By nesting all 184 rectangles also belong to the original 19-core. Every vertex of the first star additionally lies in the 24-core. The second step is tightest.

In particular all three selections are available at the same base if it reaches 87,808. These are separate existence statements. Their sizes cannot be added.

# 22   How many bases must support four stars?

Let N(q) count bases with Dₑ strictly above q. Split the bases into two groups and use the per-base ceiling of §4.

```
D ≤ 92,625q + (244,608−q)N(q)
```

Using D≥28C and rounding upwards gives the lower bounds below.

```
q        N(q)     leaves
87,466    202     47   50   44   39
87,637    101     54   49   44   39
87,682     75     50   50   44   39
87,807      1     all three + §19
```

One may weaken the area input. If all bases were at most q, §3 would give K≥6×92,625×(87,808−q). Each limit below therefore suffices for at least one base above the corresponding threshold.

```
q        87,466        87,637       87,682
K ≤     190,066,499    95,033,249   70,024,499
```

# 23   Centres and disjoint stars across bases

For each threshold combine hitting sets across bases. When D≥28C their total size is at least the quantity below, which also bounds the number of eligible centres in the specified cores from below.

```
ceil(92,625 × (87,808−U) / 72)
```

The vertices of any maximal disjoint star family form a hitting set. Divide by the number of vertices per star and round up. The last column is a lower bound on the number of bases above U.

```
k   leaves      centres       stars    bases
19    54      1,126,938      20,490     515
19    50      4,885,969      95,804   2,191
19    49      5,701,584     114,032   2,547
19    44      9,945,610     221,014   4,353
19    39     14,413,480     360,337   6,178
24    47        699,834      14,580     321
```

Read each row separately. In particular the 19-core has at least 14,413,480 vertices and the 24-core at least 699,834.

# 24   Verification boundary and remaining problem

Lean verifies uniqueness of short routes, capacity for supplied route lists, the algebra of the distance tables, six sets of pair and cell inequalities, summation and the four selections from restricted neighbour lists.

A separate program rebuilds margins from cycle subsets, enumerates nonnegative tables, checks coverage of actual cycle alignments and recomputes 695,952 pair tests and 1,944 cell tests using integers and fractions.

The manuscript derives the matchings, core order, capacities and incidence identities for a Moore graph. Section 3 uses earlier global input. Lean starts from explicit structural and counting hypotheses.

The four stars have not been proved incompatible. The next question is how to count mixed paths whose two edges come from different senders through one external middle vertex, without charging the same capacity twice.
