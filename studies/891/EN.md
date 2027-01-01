# Weighted cores and deletion bounds for closed rectangles

*Study 891   ·   Simultaneous partners and triples on a repeated axis*

Zijia Zhang  ·  2027-01-02  ·  Working paper, not peer reviewed

Research, writing and formalization assisted by ChatGPT.

Suppose a degree-57 diameter-two Moore graph exists without a Petersen subgraph. Build the partner graph on the six classes of based rectangles of Study 887. Let C count based cells and let D be the weighted area of §2.

If D≥28C, some induced subgraph has minimum degree at least 10 and at least 155,662 vertices of degree at least 46 within it. Lowering its maximum degree to 45 requires at least that many vertex deletions.

The deletion bound also guarantees 3,312 vertex-disjoint stars, each consisting of a centre and 46 partners.

Separately, the 19-core contains at least 2,012,021 vertices. The sets can overlap. We prove inequalities valid for every subfamily, exploiting the joint constraints of a repeated axis on a third rectangle.

Section 3 explains the input on D. A global positive Petersen lower bound remains open here.

# 02   Bases and counting units

Fix an unoriented edge xy. The other neighbours of x and of y label rows and columns respectively. Each pair of labels has a unique common neighbour, called a cell. The absence of triangles and squares makes the cells distinct and exhausts the vertices.

```
2 + 112 + 56² = 3,250
```

Choose cyclic orders on rows and columns and require the simultaneous successor edge at every crossing. Reversing both orders gives the same rectangle. Allow transposes of the sizes below. Write aᵢ for area and dᵢ for weight per cell.

```
type         35    45    46    55    56    66
aᵢ           15    20    24    25    30    36
dᵢ            3     2     2     2     2     2
aᵢ dᵢ        45    40    48    50    60    72
```

Sum the last row over rectangles to get D. Partners share a base and intersect, with different row sets and different column sets. Rectangles are vertices and partner pairs are edges of the partner graph.

# 03   Input and scope

There are 92,625 bases. Cells retain their bases, so a host vertex may occur in counts at several bases.

```
C = 92,625 × 3,136 = 290,472,000
28C = 8,133,216,000
```

Study 886 §§13–14 and Study 887 §§19–20 give the input below. L is five times the total count of positions outside transpositions in the pentagon exterior permutations. Match children around the three branches of each claw. A k-cycle contributes 3k positions. R counts positions of period at least seven. E is the earlier nonnegative correction.

```
K = 16R + 54(L−871,416,000) − E
168C ≤ 6D + K
```

If every pentagon has just three positions outside transpositions and R=0, then K≤0 and D≥28C. The local estimates of §§4–16 apply to any subfamily without requiring this lower bound for the subfamily.

# 04   Restrictions that survive deletion

The 55 grid neighbours of a cell occupy distinct other rows and columns, since repetitions give short cycles. Each pair of rows or columns carries a perfect matching. The row matching of a directed grid edge determines its entire column cycle, and the column matching determines its row cycle.

Intersecting rectangles cannot share an undirected step on either axis. Follow a common row step from any common column to obtain a repeated grid edge. At a cell the two neighbouring row labels of each rectangle are therefore disjoint from all other such pairs. The same holds for columns.

By Study 887 §5 each rectangle at a cell also gives a distinct transposition of the pentagon exterior permutation. With no fixed point, at least three of its 55 positions lie outside transpositions, so the multiplicity m is at most 26.

Fix any subfamily. Recompute all multiplicities, degrees and repetitions of axis sets within it.

# 05   The basic charge on one axis

Fix a column and consider the rectangles containing it. Call one the sender and another the receiver. Each row step of the sender lying in the row set of the receiver occupies an internal neighbour label there at each of its two endpoint cells.

For a receiver with n rows, each cell has at most n−3 places besides itself and its two neighbours. By §4 different senders cannot use the same place. At most one other rectangle has the same row set since three would require six neighbouring labels and n−1≤5.

For cycles of lengths n,u sharing h labels, the first has at least e(n,h) internal steps. Each omitted label cuts at most two steps. The two cycles cannot repeat a step.

```
e(n,h) = max(0,2h−n)
1 ≤ h ≤ min(n,u)
2(e(n,h)+e(u,h)) ≤ h(h−1)
```

# 06   When a six-row set repeats

Suppose two senders at a fixed column use the same six rows. Their row cycles are edge-disjoint and form a four-regular graph on six vertices. In the complete graph they omit exactly a perfect matching.

If a third rectangle uses exactly three of those rows, at most one of the three possible edges on this triple is missing. Together the senders have at least two internal steps and take at least four endpoint places from the receiver. The separate bounds e(6,3) give only zero.

Fix one six-cycle and enumerate edge-disjoint second unoriented cycles. There are three choices. Check twenty triples in each.

```
induced edges           2      3
triples                36     24
```

The two senders cover exactly the same six sites in this column, so the pair cannot change along the six sites. Next group by the fixed column, the six-row set of the senders and the receiver. Exchange rows and columns for the other direction.

# 07   Allocating the four places

For every six-row sender and receiver sharing exactly three rows, assign ρ at each of the three shared cells. A double group needs 6ρ. Set 2τ=3ρ. The four endpoints of §6 each pay τ, covering that amount.

If only one sender uses this six-row set in the column, reserve ρ for each of the other m−1 rectangles at each of its sites. This covers all such meetings of the sender.

For instance, the six-cycles 012345 and 024153 supply two edges and one edge respectively on the triple 0,1,2.

# 08   Three by five meets six by six

Let a six by six F and a three by five G share three rows and three columns. Put the three-label axis of G on the rows. The three common rows are pairwise adjacent in G and must alternate in the six-cycle of F.

Use coordinates modulo six in the F orders, with rows 0,2,4 shared. Reverse both orders of G if necessary so its row step adds two. Let e₅,e₆ count internal column steps on the common triple in G and F respectively.

```
e₅ ≥ 1        e₆ ≥ 0        e₅+e₆ ≥ 2
```

The first two inequalities follow from §5. For the last suppose e₅=1 and e₆=0. The common columns alternate in F. In the five-cycle of G the gaps starting at its sole common column step must be 1,2,2.

Translate to start this column step at 0. Along G the only possible orders of common columns are 0,2,4 and 0,4,2.

# 09   Two short-cycle contradictions

For order 0,2,4 one step in G and two in F have the same ends, giving a triangle.

```
G     (0,0) → (2,2)
F     (0,0) → (1,1) → (2,2)
```

For order 0,4,2 the next gap from column 4 to column 2 in G has length two. Write j for the intermediate column. Two backward steps in F give the same endpoint.

```
G     (0,4) → (2,j) → (4,2)
F     (0,4) → (5,3) → (4,2)
```

The middle vertices have different rows, giving a square. This proves the last inequality in §8. The check program separately constructs both sets of simultaneous edges and tests adjacency and common neighbours.

Fix F and name the two exterior columns. Vary the row set, column triple and G column order. Removing shared steps leaves 432 choices. All 48 at the putative minimum contain a short cycle.

# 10   Avoiding double use

Each internal neighbour place of a receiver on one axis pays p from the next section. All p≥τ. Ordinarily pay for the minimum step count of §5. For a six-label sender sharing three labels with the receiver the minimum is zero, so reserve τ per actual endpoint for §7 first.

In the meeting of §8 let γ be the price on either F axis and P the price on the five-label axis of G. We use P≥γ+τ. In each common row the column endpoint payments satisfy

```
2γ e₅ + 2P e₆ ≥ 2γ + 2γ + 2τ e₆
```

The first term pays the usual minimum for e₅. The second is extra, and the last is reserved for triples. Three common rows give a total extra charge of 6γ. No other meeting receives this addition.

The endpoint places belong to individual receivers. At a fixed endpoint on a given axis the sender using a label is unique, so these payments hold simultaneously.

# 11   Three sets of coefficients

Types follow §2. Each side contributes w to a meeting at a cell. The prices p,r apply to places on the shorter and longer axes, and q,s to equal sets on those axes. T is the value per partner to this side. Transposition exchanges the axis parameters.

```
        w     p     r     q     s      T
A35   600    30   300     0     0   1200
A45   315   300   300     0     0   1260
A46   525   270   200     0   125   3030
A55   295   300   300     0     0   1180
A56   430   225   170     0    90   2850
A66   520   140   140   240   240   4320
B35   257    12   129     0     0    514
B45   133   129   129     0     0    532
B46   223   114    86     0    51   1290
B55   123   129   129     0     0    492
B56   179    97    73     0    33   1180
B66   224    60    60   104   104   1872
C35  1330     0   665     0     0   3960
C45   612     0   306     0     0   3960
C46   566   384   288     0     0   3960
C55   531   266   266     0     0   3960
C56   483   328   248     0     0   3960
C66   440   270   270     0     0   3960
```

# 12   Testing each intersection

The triples (ρ,τ,γ) for the three schemes follow. Linear programming guided the choice. Only integer checks enter the proof.

```
A (20,30,140)    B (8,12,60)    C (0,0,270)
```

On an axis take lengths n,u, prices p,p′ and repeat charges q,q′. Brackets denote indicators. Define

```
f(h) = 2p e(u,h) + 2p′ e(n,h)
       + h(q+q′)[n=u=h]
v(h) = h [h=3] ([n=6]+[u=6])
```

For overlaps h,k use indices 1,2 to distinguish the axes. Let δ indicate exactly the case of §8.

```
J = k f₁(h) + h f₂(k) + 6γδ
V = k v₁(h) + h v₂(k)
(wᵢ+wⱼ) hk ≤ J + ρV + (Tᵢ+Tⱼ)[partners]
```

Fix the first orientation and try both for the second. Vary both overlaps from 1 to 6. Of 2,592 cases, 1,259 satisfy §5. Check the last inequality in every such case for each scheme.

# 13   Two examples of the charges

Take scheme B. Two six by sixes share three rows and three columns. The ordinary minimum can vanish on both axes. Four directed six-label sender roles each contribute three times three.

```
(224+224) × 9 = 4,032
8 × 36 + 2 × 1,872 = 4,032
```

Without the triple charge the right side falls short by 288. Now take a three by five and a six by six sharing three rows and columns. The former has three internal row steps and at least one internal column step, each counted in three transverse positions.

```
(257+224) × 9 = 4,329
J = 2 × 60 × (3+1) × 3 + 6 × 60 = 1,800
ρV + Tᵢ+Tⱼ = 8 × 18 + 514 + 1,872 = 2,530
```

There is one unit of slack. Omitting the extra charge in §10 would leave a deficit of 359. These examples show the roles of repeated supports and short cycles.

# 14   The budget at one cell

On an axis of length n take price p and repeat charge q. For a six-label axis repeated at this transverse position, actual receiver places pay for triples by §7. The sender needs only q for repetition. Without repetition it reserves (m−1)ρ instead.

The two reserves on that axis are alternatives. Sum the following quantity over the axes to obtain the per-cell budget Bᵢ(m) of type i.

```
(n−3)p + max(q, [n=6](m−1)ρ)
```

For instance, on a B six by six both alternatives per axis are 104 at m=14. The combined budget is 568. Even when repetition varies by column, take the larger amount using the local m.

Summing over all meetings, §§5–10 bound the sum of J and ρV by the total cell budget. Every payment is made on the base of the meeting.

# 15   Seven subfamily inequalities

Use the indicated scheme from §11 with the parameters below. U is a bound on the weighted area per base subject to §16.

```
set     b       λ        B        U
A      40    3180    81120    79997
A      41    3264    84864    81536
A      42    3300    87360    83018
A      43    3240    87360    84555
B      44    1484    40768    86151
B      45    1458    40768    87687
C      36    3482    95760    86244
```

For every row, every type and each 0≤m≤26 check

```
m (λdᵢ + Bᵢ(m) + bTᵢ/aᵢ) ≤ m(m−1) wᵢ + B
```

Lean clears denominators with the common multiple 1800. At a nonempty cell sum the inequalities over its rectangles and divide by m. For an empty cell retain B on the right. Sum over the complete cell tables of any selected bases.

# 16   Regrouping by partner degrees

Let S be any rectangle subfamily on the chosen bases. Let c count their cells, including empty ones, and D(S) be weighted area. Summing (m−1)wᵢ per rectangle at each cell and regrouping by meetings gives exactly the total left side of §12.

Each rectangle pays bTᵢ/aᵢ at aᵢ sites for a total of bTᵢ. Use §14 to cancel the budgets. Each partner edge contributes the two endpoint prices T, giving

```
λ D(S) + b Σ Tᵢ ≤ B c + Σ Tᵢ degₛ(i)
```

Both sums run over the vertices of S. If the weighted degree sum is at most b Σ Tᵢ, then on one base

```
D(S) ≤ U = floor(3,136 B / λ)
```

Maximum degree at most b suffices. For scheme C all T are equal so average degree at most 36 suffices. The next section allows some initial degrees to be very large.

# 17   Peeling to a stable core

Fix one parameter row. Give edge ij weight Tᵢ+Tⱼ. Whenever the current sum of incident weights at i is at most bTᵢ, delete i and its incident edges. Call the terminal graph the stable core for this row.

If all vertices of a subset strictly exceed their thresholds inside it, no first vertex of that subset can be removed. Its incident weight can only increase in a larger set. The core contains every such subset and is itself stable, independently of deletion order.

Each deletion loses at most as much total edge weight as total threshold. A removed edge is counted once when its first endpoint leaves.

For an equal-weight example, set the threshold to one edge weight. A four-clique with two added leaves retains the clique after the leaves are removed.

# 18   Internal degrees and deletions

Let T be the largest endpoint value in the scheme, attained on six by sixes. Every type i vertex retained in the core has internal degree at least

```
1 + floor(bTᵢ / (Tᵢ+T))
b      35    45    46    55    56    66
40      9    10    17     9    16    21
41      9    10    17     9    17    21
42     10    10    18    10    17    22
43     10    10    18    10    18    22
44     10    10    18    10    18    23
45     10    10    19    10    18    23
36 C   19    19    19    19    19    19
```

If the core has maximum degree at most b, its total edge weight is at most its total threshold, by splitting each edge weight between the endpoints. Undo the deletions of §17 to obtain the same aggregate bound for the original subfamily. Hence U applies.

Scheme C deletes precisely the vertices of degree at most 18. Its terminal graph is the ordinary 19-core. For this row we test whether the core is empty.

# 19   Recomputing after arbitrary deletions

Let Q be the core of the full family for one parameter row. Take any set X such that Q minus X has maximum degree at most b. Deleting X from the full family and recomputing the core gives a core with the same degree bound.

Indeed the new core is still a stable subset of the original graph and hence lies inside Q. It avoids X as well. This inclusion suffices. For scheme C require X to empty the original core, which empties the new one too.

No partner edge crosses bases, so apply §18 separately on each base. Each deleted vertex removes at most 72 weighted area units.

```
D ≤ 92,625 U + 72 size(X)
Δ = 28C − 92,625 U
```

When D≥28C every successful deletion requires at least ceil(Δ/72) vertices. Round down the area bound on each base before summing.

# 20   Six degree thresholds and one core bound

For the first six rows put j=b+1. Delete every vertex of internal degree at least j from that row's core. This leaves all degrees below j. So the deletion floor N is also a population floor for high-degree rectangles within that core.

```
j             Δ              N
41      723,493,875     10,048,527
42      580,944,000      8,068,667
43      443,673,750      6,162,136
44      301,309,125      4,184,849
45      153,479,625      2,131,662
46       11,207,625        155,662
19-core 144,865,500      2,012,021
```

The last row counts the whole 19-core. The corresponding degree floors hold in the full graph since adding vertices cannot lower degrees. The cores may differ across rows. The counts cannot be added and do not locate all 155,662 vertices in the 19-core.

For the full family Study 890 gave 203,844 and 79,803 for the first two thresholds. This deletion argument does not use the individual ceiling of 873.

# 21   Vertex-disjoint stars and distinct bases

In the corresponding core of §20 repeatedly choose one vertex with at least j neighbours and any j current partners. Remove all j+1 vertices. At termination the removed set meets §19, so there are at least ceil(N/(j+1)) groups.

The groups share no rectangle. Edges among leaves are allowed and cells may overlap. A base providing a high-degree vertex has weighted area at most 26×3×3,136=244,608. Every other base has at most U.

```
bases ≥ ceil(Δ / (244,608−U))
j         stars       bases
41       239,251      4,396
42       187,644      3,563
43       140,049      2,746
44        92,997      1,883
45        46,341        969
46         3,312         72
19-core        —        915
```

The final line counts bases with a nonempty 19-core. Star and base bounds are separate. No uniform distribution of the selected stars is claimed.

# 22   Total number of partner pairs

Let G count all rectangles and Y count unordered partner pairs. The uniform endpoint price of scheme C gives directly from §16

```
3,482 D + 36 × 3,960 G ≤ 95,760 C + 7,920 Y
7,920 (Y−18G) ≥ 1,736 C       if D ≥ 28C
Y ≥ 18G + 63,669,116
```

Since a vertex contributes at most 72 weighted units, G≥112,961,334. It follows that

```
Y ≥ 2,096,973,128
```

Study 887 gave 2,075,664,500 under the extremal pentagon and claw assumptions. Keeping G in the formula gives more information. Each deletion of a vertex of degree at most 18 preserves or increases Y−18G.

Thus within the 19-core itself, the number of edges exceeds eighteen times the number of vertices by at least 63,669,116. Vertices may share partners and each unordered edge counts once.

# 23   Allowing long periods

Here we use only the global input of §3. For every successful deletion set in §19 we obtain

```
432 size(X) ≥ 6Δ − K
```

Thus K<6Δ forces the corresponding high-degree vertex or nonempty 19-core. At the minimum pentagon long count we have K≤16R. Each upper limit on R below suffices for existence of the indicated object.

```
j             R limit
41          271,310,203
42          217,853,999
43          166,377,656
44          112,990,921
45           57,554,859
46            4,202,859
19-core      54,324,562
```

For example at R=4,202,859 the degree-46 margin 6Δ−16R is still 6. One more position exhausts this estimate. The relaxed limits give existence. Quantitative conclusions require the formula with K above.

# 24   Verification scope and open questions

Lean 4.19.0 checks 39 theorems using the standard library. Geometry treats normalized short paths, endpoint costs and reserves on repeated axes. The pairTable and cellTable theorems check the integer tests of §§12 and 15.

Sum.master derives the aggregate inequality from incidence identities and capacity constraints. Prune handles weights, rounding and population bounds. Stable verifies monotonicity and the inclusion after recomputation.

The manuscript supplies the passage from a graph to these data, order normalization, actual peeling and star selection, and earlier global inputs. A separate program checks cycles, meetings and exact fractions. See README and replay.sh.

We have not excluded coexistence of the required cores or derived D≥28C from Petersen exclusion alone. Simultaneous exterior matching completion for several stars at a base is a remaining question.
