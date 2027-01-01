# Exterior permutations and a bound on partners

*Study 889   ·   Cycle constraints on simultaneous completion*

Zijia Zhang  ·  2027-01-01  ·  Working paper, not peer reviewed

Research, writing and formalization assisted by ChatGPT.

Suppose a Moore graph of degree 57 and diameter two exists and contains no Petersen subgraph. For the six classes of closed rectangles of Study 887, the number of partners of any rectangle F at its base satisfies

```
d(F) ≤ 874
```

Study 888 gave 876. To exclude 875 and above, we track a single exterior row across a whole line of residual positions. Even mutually compatible local choices can prescribe arcs that admit no cycle decomposition.

The ceiling needs no restriction on pentagon long positions or claw periods. Section 21 gives a global consequence with two additional hypotheses. A positive global lower bound on Petersen copies remains open here.

# 02   Base, rectangles and capacity

Fix a base xy. Its endpoints have 56 other neighbours each, labelling rows and columns. Write (r,c) for the unique common neighbour of row r and column c. Diameter two and the exclusion of triangles and squares give distinct labels and exhaust the graph.

```
2 + 112 + 56² = 3,250
```

The 55 grid neighbours of a cell use every other row and column once. Each pair of rows, or columns, therefore carries a perfect matching. In a closed rectangle the rows and columns have cyclic orders. Every crossing is adjacent to the crossing one step forward on both axes. Allow transposes of

```
3×5    4×5    4×6    5×5    5×6    6×6
```

Partners share a base and a cell and differ in both support sets. By Study 887, §§3–5, each rectangle through a cell uses a distinct transposition in the exterior pentagon permutation, with at least three labels left. Thus at most 26 rectangles pass through a cell. Area at most 30 gives at most 750 partners.

# 03   Two readings on a six by six

Fix a six by six rectangle F. Use its cyclic coordinates modulo six and translate the cell of interest to O=(0,0). Write π(0,i)(c)=t when (0,c) is adjacent to (i,t). Read the image and the preimage at column zero.

```
E(i,j)    (0,0) ∼ (i,j)
B(i,j)    (i,0) ∼ (0,j)
```

Each reading bijects the other rows and columns. A rectangle through O uses the same neighbouring pairs of rows and columns in both readings, with the pairing interchanged. An edge determines both cyclic orders via the two matchings, so distinct rectangles cannot reuse it.

E(i,j) and B(i,j) cannot coexist. The opposite diagonals together with eight cell-to-label edges, four branch edges and the base would form a Petersen graph.

# 04   Local records at full cells

Aside from the two steps of F, the available internal labels are 2,3,4. If all three rows match internally in the forward reading, short diagonal paths forbid equal indices. Each remaining permutation (3,4,2) or (4,2,3) makes two adjacent cells neighbours of O, giving a triangle.

A singleton partner shares just one cell and takes two exterior rows and columns. Applying the argument also after transposition gives at most 24 singletons per cell. Call a cell full when it has 24. At most one further partner G can meet it there.

A vertical record means G has internal neighbouring steps only along the row coordinate. Its two exterior neighbouring columns exhaust the exterior supply. It takes one or two internal neighbouring rows, leaving n=2 or n=1 respectively. Swap axes for a horizontal record.

With no internal step on either axis all three rows would match internally, already excluded. We handle steps on both axes separately.

# 05   Arrows and compatibility

In a vertical record both readings have n extra internal edges on identical row sets. Their column sets differ. Equality would repeat a column for the internal row when n=1 or for the sole unoccupied exterior row when n=2, violating §3.

Draw an arrow along each internal neighbouring step of G to the corresponding shared cell on that axis. There are 3−n arrows. A recorded target is full and must have the same extra partner G, so it points back. For overlaps at most three, both ends and their targets together occupy at most three cells.

Starting with 36 fixed edges, test single edges and pairs. Forbid shared coordinates, matching conflicts, triangles, squares and opposite diagonals. This leaves 108 candidates and 432 conflicting pairs. Each n gives eight records per orientation, 32 in all. A record specifies all extra internal edges in both readings.

# 06   One exterior row across six cells

Suppose all six cells in internal row r have vertical records. At each cell remove the neighbouring rows used by F, its 24 singletons and the extra partner. For exterior row u let J(u) consist of the columns where u remains.

If c belongs to J(u), then t=π(r,u)(c) is internal since the vertical record exhausts exterior columns. If a rectangle used u at (r,t), the reverse reading would place this very edge in that rectangle. It would also use u at (r,c), contradicting availability there.

Thus t also lies in J(u). An injection of a finite set into itself is a permutation. Fixed points and transpositions are forbidden. Steps have offsets 2,3,4. The candidate columns unused by internal edges in the forward reading are exactly the destinations for these free exterior rows.

The same argument gives a local rule. Neither a free outgoing nor a free incoming arc of a vertical record can meet a horizontal record in that row. All exterior rows there are occupied.

# 07   Two obstructions to decomposition

Each arc has just one exterior row since a cell has only one neighbour per other column. The residual arcs must partition into simple directed cycles of lengths three to six. Cycles may share vertices.

The tables list destinations j by source i. In A every step adds two or three. The number of threes is even, and two consecutive threes violate simplicity. Thus a cycle has length three using only twos or length five using two threes.

Twelve arcs would require four triangles, missing the threes. Section 19 checks B.

```
i       A(i)        B(i)
0       2,3         2,3
1       3,4         4,5
2       4,5         0,4
3       0,5         1
4       0,1         0,1
5       1,2         2
```

# 08   Two kinds of three-site packets

Write a=24−s. First remove the k doubles with both ends full. Each takes two sites whose single arrows point to each other. Remove two further kinds of packets, totalling t packets of three sites each.

The first kind is a triple partner with all shared cells full. They lie on one line. Its internal neighbouring steps form a graph on three vertices without isolated vertices. This is a triangle or a path of two edges. Call the triangle case a closed triple.

The other kind has a centre with a=1 incident to two doubles with full opposite ends. Both full ends point to it and exhaust its two places. The two doubles are offset by one missing singleton, again giving net contribution one.

All packets are disjoint from one another and from the k doubles. No removed site has capacity left for another nonsingleton partner.

# 09   Counting the remaining sites

There are f remaining full sites, of which v₀ have no nonsingleton partner. Write X for the remaining deficient sites. At a site in X, g counts doubles with a full opposite end and b those with a deficient opposite end. Let h count partners sharing at least three sites and v count unused places.

```
g+b+h+v = 1+a       a ≥ 1       (a,g) ≠ (1,2)
```

Let Z list the remaining partners with at least three shared cells. Each has overlap q and n deficient incidences. From here n denotes that incidence count. If q=3 at least one incidence is deficient. Sums are over X or Z as appropriate.

```
2k + 3t + f + size(X) = 36
Σh = Σn       f + Σn = Σg + v₀ + Σq
```

Write M for the partner count of F. Start with 24 singleton places per cell and use the net contribution of §8 to obtain

```
M + Σa = 864 + k + t + Σg + Σb/2 + size(Z)
```

# 10   An integer condition for high degree

Assign cost p to each deficient site and z to each member of Z. Total E also includes every unused place. This scalar E is distinct from the edge notation of §3.

```
p = 3a − 2g − b − h       z = q + n − 4
E = Σp + Σv + v₀ + Σz
```

Section 9 gives p=2a−1−g+v. If a=1 then g≤1. If a≥2 then g≤1+a≤2a−1. Thus p≥0, and p≥1 when g=0. Also z≥0 since q=3 requires n≥1.

Expand the sums and eliminate f, Σh and Σn. The key identity is

```
E + 4M = 3,492 + 2k + t
M ≥ 875   ⇒   0 ≤ E ≤ w = 2k + t − 8
```

Only systems with 2k+t at least eight require enumeration. In particular, w=0 forces every individual cost to vanish.

# 11   The finite search inputs

A record prescribes internal edges and excludes unlisted edges in both readings. Incompatibility includes contradictory edge requirements, conflicting required edges, failure to reciprocate and the orientation restriction of §6. Records from §8 also satisfy the three-site restriction of §5.

There are 720 placements of recorded doubles with full ends. Generate a triple on full sites by starting at a cell with two arrows and testing the records at both targets. For the second kind of packet fix a centre and two distinct full sources pointing to it.

```
closed triples                 192
three-site paths             2,592
two doubles at one centre    2,520
total                        5,304
```

Require disjoint supports and agreement of all cross-packet records. Arrows describe only neighbouring steps. Nonconsecutive shared labels on a cycle need not point to one another.

# 12   Coverage of the search

For k≥1 root at a full-ended double. Swap axes to put its ends in one column. Exchange ends if needed and translate to row offset 2 or 3 from the origin. This leaves 18 roots. Add compatible doubles in increasing order among the neighbours, then add packets.

For k=0 with a packet other than a closed triple, translate one recorded site to the origin and transpose its arrows to vertical. Minimize lexicographically over such choices. The 74 roots admit at most six packets each in total, short of eight.

Otherwise all packets are closed triples. Use a normalized root again. At every branch check all intermediate choices meeting the threshold. Actual selections need not be maximal compatible families.

There are 5,832 rooted records. Rechecking the union of required edges for short cycles, matching and opposite diagonals leaves 2,910. Different roots can represent the same configuration.

# 13   When a site must pay

Let R be the remaining sites. Keep records compatible with the fixed ones whose arrows all land in R. Drop the three-site restriction on arrow endpoints here because remaining partners can have larger overlaps.

Mark the origins and targets of the retained records. For each unexcluded candidate edge with all four corners in R, mark those four corners as well. An extra partner taking internal steps on both axes yields such an edge on the product of the two steps, with all four corners shared.

An unmarked full cell must be vacant. An unmarked deficient cell must have g=0, since a full opposite end would point to it. Hence the number of unmarked cells is at most

```
D = v₀ + size({x ∈ X : g(x)=0}) ≤ E ≤ w
```

This removes 1,604 rooted records. Marking even mutually incompatible possibilities can only underestimate the compulsory cost.

# 14   Six simultaneous line constraints

Another family uses only closed triples. Among the remaining sites there is no four-corner candidate from §13 and no surviving single-arrow record. Thus every deficient site has g=0. Any full site with an extra partner must have a surviving record.

After transposition if needed, each row allows just one common vertical record at its six cells. It has two arrows. The extra forward edge has offset (3,2) or (3,4), paired with (3,4) or (3,2) in reverse. Choices are constant along each row.

A completely recorded row leaves forward offsets 3,4 or 2,3. Reversing column labels as needed gives A in §7. Each row therefore needs a deficient or vacant site. The rows are disjoint.

```
6 ≤ D ≤ w ≤ 4
```

The last bound uses k=0 and t≤12. This contradiction excludes 1,116 records.

# 15   Structure at zero cost

All 190 remaining records have 2k+t=8. By §10, M at least 875 requires E=0. Every full cell has an extra partner and every deficient cell exhausts its capacity.

Setting p=v=0 gives g=2a−1. Using g≤1+a and the prior removals of §8, the remaining deficient cells have only three types.

```
type        a     g     b     h
I           2     3     0     0
II          1     1     1     0
III         1     1     0     1
```

Every member of Z satisfies q+n=4. It either shares four full sites, or shares three sites with precisely one deficient site. That deficient site is necessarily of type III.

We can now partition R into groups of four. First we rule out the case of four full sites taking internal neighbouring steps on both axes.

# 16   Excluding two internal steps on a square

If a four-full-site partner steps internally on both axes, its intersection is two rows by two columns. The pair of labels is consecutive on each axis of the partner. There is an internal diagonal e. Translate one endpoint to the origin. Six possibilities remain.

At each corner there are 24 singletons. In the reading containing e the extra partner pairs one exterior row to an exterior column as well, leaving at least one of two remaining internal rows to match internally. In the other reading it pairs both an exterior row and an exterior column to internal labels. Both remaining internal rows must then match internally.

Enumerate both readings, reject conflicting pairs and reconcile required and forbidden edges at the four corners. The other endpoint is numbered 6r+c.

```
endpoint           15   16   20   22   26   27
joint choices       0    1    0    0    1    0
valid unions        0    0    0    0    0    0
```

Each surviving assignment requires a triangle on vertices 0,16,26.

# 17   The four possible groupings

Type I groups with its three full sources. Type II pairs with another type II via a double, each bringing one full source. Type III groups with the two full sites of its triple and the full end of its double.

The last kind is a partner sharing four full sites. By §16 each site takes internal steps on just one axis and has a record. Its four cells form a Cartesian product.

These groupings use all remaining nonsingleton partners. The partners in the table determine the group of each deficient site. Each full site belongs to just one group. The groups are disjoint and cover R.

In the PDF diagram, solid dots denote full sites and hollow dots deficient ones. Shading marks a triple or quadruple. Lines indicate relations within a group.

# 18   Checking four-site covers

Assign records to the full cells of each candidate group. Check agreement and targets within it. Type I has three single arrows to one cell. Type II has two to distinct deficient cells. In type III pick one arrow to the deficient cell. The remaining triple is collinear and the arrows at its two full sites stay within it.

For four full sites require all arrows to stay in the four-set. Check all cross-group record pairs as well. No common allocation of exterior labels is assumed between groups.

Branch on every eligible group containing the least uncovered site. Remove covered positions and keep only compatible successors. Every actual cover follows a branch at each step, taking at most seven steps on these inputs.

```
remaining cells    12   16   20   24   28
inputs              8   32  112   24   14
complete covers     0   32    0    0    0
```

Each input on 16 sites has exactly one candidate cover.

# 19   Why the final 32 covers fail

For each complete cover search rows of six vertical records, also after transposing. Read the unused internal destinations forward and check the incoming arcs in reverse. Take the first line failing decomposition. Translating or reversing its column labels gives A seven times and B twenty-five times.

In B the only allowed simple cycle containing 0→2 is the first one below. Returning from 2 to 0 closes a transposition. Continuing from 4 to 1 after 2→4 cannot return to 0 without repeating a vertex.

```
0 → 2 → 4 → 0
2 → 0 → 3 → 1 → 5 → 2
```

After removing the first cycle, the one containing 2→0 must be the second. Turning from 1 to 4 would force a return to 1. The remaining arcs are 1→4 and 4→1, a forbidden transposition.

Choosing locally available exterior rows therefore does not suffice. Each row label must act by a permutation along the line.

# 20   Combining the exclusions

The table accounts for all rooted records surviving §12. Each is counted under its first failed condition.

```
unmarked sites exceed budget          1,604
six lines require too many defects     1,116
no compatible four-site cover            158
no permutation on a completed line        32
total                                 2,910
```

Assume M≥875. Section 10 forces 2k+t≥8. Remove all packets of §8 and normalize at a root as in §12. This gives a record in the table. The first two exclusions contradict the bound on E. In the remaining cases E=0 forces a four-site cover, excluded by the cover test or the cycle condition.

Thus a six by six has at most 874 partners in the Petersen-free branch. Together with the bound for smaller sizes, this proves the claim for all six classes.

```
d(F) ≤ 874
```

# 21   From one rectangle to the whole graph

Assume additionally that exactly three of the 55 exterior labels at each pentagon lie outside transpositions and every claw period is at most six. Use the global counts of Study 887, §§18–22, counting rectangles separately by base.

Write A for total area, D for area weighted three on three by five and two otherwise, and H for the sum of area times partner count. Here D denotes the global weighted quantity.

```
C = 290,472,000      28C ≤ D ≤ 3A
100D + 161A ≤ 4H + 2,800C
```

Thus 4H≥161A. Let Z₄₁ count rectangles with at least 41 partners. Each contributes at most 36(874−40) beyond forty times its area, giving

```
H ≤ 40A + 36(874−40) Z₄₁
120,096 Z₄₁ ≥ A ≥ 2,711,072,000
Z₄₁ ≥ 22,575
```

Study 888 gave 22,521. The increase of 54 concerns the conditional floor.

# 22   Interfaces of the formal proofs

Lean 4.19.0 checks 17 theorems with the standard library. Count.localCost and siteSum derive the cost, the bound on deficient sites without incoming double arrows and the zero-cost types. largeSum handles overlap sizes. identity proves §10 from the aggregate records.

Test.denySound handles peeling cycles from an arc set. cycleCheck reduces the two concrete masks in the kernel. stopSound proves coverage for the specified branching relation. boardsOK checks all 190 four-site cover inputs.

Count.ceiling uses Book and Profile. The former records incidence totals and the latter supplies the census case for the graph. allTypes combines the sizes. many derives 22,575 from the input inequalities of §21.

The graph interpretation, the reason for cycle decomposition, completeness of the generated tables and earlier global inequalities rely on text and computation. Lean does not derive 874 directly from the Moore graph definition.

# 23   Two searches and reproduction

grid.py constructs records from the synchronous edges and checks §16. census.py enumerates outwards from roots. It generates the Lean cycle, numerical and cover inputs and compares that text exactly against the source.

check.py regenerates packets by support, puts doubles and packets in a combined list to vary the search order, and compares multiplicities of all 5,832 records. It branches on the greatest remaining cell and uses sets to check cycles. The two computations share basic record definitions.

Arc (i,j) has bit index 6i+j. There are 28 simple directed cycles of allowed lengths on offsets 2,3,4. A decomposition is a sequence of removals of contained cycles that empties the arc set.

```
A   6,501,631,500       B   4,345,895,948
sh replay.sh
PAGES=1 sh replay.sh
```

The second command also renders both papers and checks 48 page image digests.

# 24   Cases still to address

We excluded 875 and 876. To test 874, substitution of M=874 in the identity gives

```
E = 2k + t − 4
```

The packet threshold drops from eight to four. Branches previously at zero cost can now spend four units. One deficient or vacant site can break a line previously forced to close under a permutation. Extending only the zero-cost cover search would miss this case.

For an incomplete line, one can seek a partition of residual arcs into cycles and paths. Each open path needs room for both ends. Joint matching constraints would control whether several exterior rows can use the same gaps.

The conditional floor 41 and the ceiling 874 remain far apart. Even many rectangles meeting the lower threshold have yet to force a Petersen subgraph.
