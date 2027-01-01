# Simultaneous completion for closed rectangles

*Study 888   ·   Singleton partners and inverse matchings*

Zijia Zhang  ·  2027-01-01  ·  Working paper, not peer reviewed

Research, writing and formalization assisted by ChatGPT.

Suppose a Moore graph of degree 57 and diameter two exists and contains no Petersen subgraph. For the six classes of closed rectangles in Study 887, the partner count of each rectangle satisfies

```
d(F) ≤ 876
```

The previous bound was 882. We compare both directions of each row matching and classify partners meeting in two cells. The bound requires no restriction on claw periods or long positions of pentagons.

Among the 816 singleton partners of Study 887, a specified set of 29 already prevents completion. A repair by deletion must remove at least 15 of the 816. The existence of a Petersen subgraph in every such Moore graph remains unresolved here.

# 02   Matchings at a base edge

Fix a base edge xy. Use the 56 neighbours of x other than y as rows and the 56 neighbours of y other than x as columns. Write (r,c) for the common neighbour p(r,c) of row r and column c.

Diameter two and the absence of triangles and squares give existence, uniqueness and separation from the base and its labels. A coincidence between cells would give two rows or two columns a second common neighbour. These vertices exhaust the graph.

```
2 + 112 + 56² = 3,250
```

Each cell has 55 neighbours in the grid. They avoid its row and column and use pairwise distinct rows and columns. Two rows r and u therefore carry a perfect matching, as do two columns.

```
(r,c) ∼ (u,t)    ⇔    π(r,u)(c) = t
π(u,r) = π(r,u)⁻¹
```

# 03   Objects and two exclusions

A closed rectangle has cyclically ordered rows and columns, with no repetition on either axis. Each crossing is adjacent to the crossing of its two successors. Reversing both orders gives the same object. We count the following sizes and their transposes.

```
3×5    4×5    4×6    5×5    5×6    6×6
```

Partners at the same base share a cell and differ in both their row sets and their column sets. A directed grid edge fixes the column cycle via its two rows and the row cycle via its two columns. Distinct rectangles cannot reuse a grid edge.

The two diagonals across any two rows and two columns cannot coexist. Otherwise the four cells, the four axis labels and x,y give ten vertices. The base, four branch edges, eight cell-to-label edges and both diagonals form a Petersen graph.

# 04   Capacity and residual labels

Rectangles meeting at a cell cannot repeat an unordered consecutive pair on either axis. Starting in a shared column or row would repeat an edge by uniqueness. Thus their two neighbouring rows per rectangle are all distinct, and likewise for columns.

Transport the 55 external labels around the star order of the pentagon x,r,(r,c),c,y. If a rectangle has preceding and following rows u,v and next column b, the transport sends v to u as below. Reversing the rectangle sends u to v.

```
v → (v,b) → b → (r,b) → (u,c) → u
```

A fixed point gives an outer pentagon and five spokes, hence a Petersen graph. There are at most 26 disjoint transpositions. See Study 887, §5. After the central rectangle, at most 25 partners remain per cell. Area at most 30 immediately gives the bound 750.

# 05   An exterior match is compulsory

Fix a six by six rectangle F and number its internal rows and columns from 0 to 5 in their cyclic orders. Internal indices are modulo six. Translate the cell in question to O. Its neighbours include (1,1) and (5,5).

If the neighbours in rows 2,3,4 are all internal, their columns permute 2,3,4. Existing diagonal paths of lengths two, three and two in F preclude equal row and column numbers. Two assignments remain.

```
(3,4,2)       (4,2,3)
```

In the first case (2,3) and (3,4) both neighbour O. In the second case (3,2) and (4,3) do. Each gives a triangle. Transposing the axes shows that at least one of the three candidate columns requires an exterior row.

A singleton partner meets F in just one cell. It occupies two exterior rows and two exterior columns and cannot take the row reserved for an internal column. Write s for the number of singletons at this cell.

```
2s + 1 ≤ 50        s ≤ 24
```

# 06   A label must be free at both cells

At (r,c) remove the neighbouring exterior rows occupied by singletons. Write U(r,c) for those left. For a necessary test we keep even labels that may be committed elsewhere. In every row we require

```
∃ t ∈ c+{2,3,4},    U(r,c) ∩ U(r,t) ≠ ∅
```

By §5 some exterior row u satisfies π(r,u)(c)=t. If a singleton occupies u at the source then the image must be exterior. If it occupies u at the target, its cyclic step in one of the two directions gives an exterior column b with π(r,u)(b)=t.

The latter contradicts injectivity since c is internal. Thus u must be free at both cells. Interchange the axes for the column test. This guarantees the need for one destination. Availability alone does not construct a matching.

# 07   A witness with 29 partners

Use the seeds of Study 887. Seed line j and translate t have ID 25j+t, both indices starting at zero. Omitting t=24 leaves 816 partners. Keep only these 29.

```
600–623      0, 9      164, 169      314
```

The first 24 leave rows 20 and 53 at (0,4). The last three groups occupy both labels at columns 0,1,2 respectively. The diagram lists occupied rows at each destination. All three destinations fail.

This obstruction uses perfect matchings and the short-cycle exclusions. It holds even if the completion is allowed to contain Petersen subgraphs.

# 08   Thirty-five failures across the axes

Apply §6 to all 816 partners. Count one failure for each cell and axis with no destination. Test exterior rows row by row, then transpose and test exterior columns. The two directions give 23 and 12 failures. A cell may count twice.

```
index          0   1   2   3   4   5
row test       3   6   6   6   2   0
column test    1   4   2   1   0   4
```

First consider rows alone. Deleting a partner at c frees two exterior rows Q. Credit this deletion with c itself and the cells at offsets 2,3,4 whose original residual sets meet Q. Retain only initial failures.

The union of the credited sets must cover every repaired failure. If the source loses no partner, its residual set is unchanged and the intersection must come from a release at a destination.

# 09   The exact one-axis deletion threshold

Use bit c for column c. Row 0 has failure mask 25. Each deletion has one of the following masks, none of which covers 25 alone.

```
0, 1, 8, 9, 16, 17, 24
```

Rows 1,2,3 require all six columns. Each deletion covers at most three. The only three-bit masks are 50 and 52 for row 1, and 22 and 38 for rows 2 and 3. In each row they intersect, so two deletions cannot suffice. Row 4 needs at least one.

```
2 + 3 + 3 + 3 + 1 + 0 = 12
```

The deletions below attain the row test, using original IDs. This equality example concerns only one direction of §6.

```
0, 2, 25, 183, 332, 52, 216, 500, 75, 227, 390, 117
```

# 10   At least fifteen deletions jointly

For each failure e, list the 150 choices of a destination and an exterior label. For each choice let J contain the IDs occupying the label at either cell. Since the original intersection is empty, J has one or two elements. Repairing e requires deleting every member of some J.

The file charges.json gives integer weights w(e) and nonnegative integers z(e,j). Order failures by axis, row and column after transposing for the second axis. Missing entries are zero. The certificate checks

```
Σ w(e) = 1,013
Σ[j ∈ J] z(e,j) ≥ w(e)       for every choice
Σ[e] z(e,j) ≤ 72             for every ID j
```

Sum the middle inequality over one successful choice per failure. For the deletion set T this gives

```
1,013 ≤ Σ[j ∈ T] Σ[e] z(e,j) ≤ 72 × size(T)
```

Fourteen deletions pay at most 1,008. At most 801 of the original 816 can remain. Sufficiency of fifteen deletions is open here.

# 11   From the sample to arbitrary rectangles

Discard the seed restriction. At each cell of F count s singleton partners, t partners sharing exactly two cells and h sharing at least three. Of the last group, l share at least four. All counts here require incidence at the cell.

```
a = 24 − s       v = 1 + a − t − h ≥ 0
```

Call a cell full if a=0. By §4 a full cell has room for at most one additional partner. If that partner shares two or three cells, the number of common rows times the number of common columns is 2 or 3. All shared cells lie along one axis.

First suppose there is just one common column. Translate the current cell to O and the common column to 0. Both neighbouring columns of the extra partner at O are exterior. They exhaust the two exterior columns left by the 24 singletons.

# 12   Two readings of a row matching

For each nonzero row i read two values. The forward one is π(0,i)(0). The reverse one is the preimage of 0 under π(0,i). Write E and B for their respective edges.

```
E(i,j)     (0,0) ∼ (i,j)
B(i,j)     (i,0) ∼ (0,j)
```

Forward values run through all nonzero columns by the neighbours of O. Reverse values also do so. For each j the vertex (0,j) has a unique match in column 0, by the perfect matching between these columns.

In both readings a rectangle through O occupies the same two rows and the same two columns, with their pairing interchanged. The same synchronous step can start one column earlier. This holds for F, the singletons and the extra partner.

# 13   Restricting the remaining internal edges

Continue with a unique common column. The extra partner must use at least one internal neighbouring row. Otherwise all three internal rows would match internally, contrary to §5. It uses one or two internal rows and leaves n=2 or n=1.

In both readings the n remaining internal rows must use internal columns. Thus E and B each give exactly n extra internal edges with the same row set. Their column sets must differ.

For n=1 equality would put both diagonals on the same pair of rows and columns. For n=2 equality would force the one unoccupied exterior row to take the same leftover internal column in both readings. Both violate §3.

A two-cell partner has just one further common row. Thus n=2 and the missing row points to its other shared cell. A three-cell partner may also give a direction when n=2. It is still counted separately.

# 14   Reproducible local classification

Start with the 36 synchronous diagonals. Try each remaining vertex pair on the 36 cells. Forbid a shared row or column, repeated neighbour labels, triangles, squares and opposite diagonals. This leaves 108 candidates. Adding two candidates at a time gives 432 conflicting pairs.

At O choose n edges of each kind as in §13 and discard conflicting pairs. Both coordinates come from 2,3,4. There are eight possibilities for each n. Interchanging axes gives sixteen more, for 32 oriented records.

For example the record below singles out row 2. In the two-cell case it points to (2,0). A record also forbids every unlisted internal candidate in these two readings.

```
E = {(3,4),(4,2)}       B = {(3,2),(4,3)}
```

Only single and pair tests are used. Missing an obstruction that requires three or more extra edges enlarges the candidate set and preserves coverage of real graphs.

# 15   Doubles with two full ends

Call a two-cell partner with both ends full a full-ended double. Write k for their number. Its n=2 records must point to one another. Distinct such partners are disjoint at their ends because a full cell has only one extra place.

Records at distinct cells agree if neither forbids an edge required by the other and no two required edges conflict. At a given cell only the identical record agrees. Translate §14 to every cell and list all agreeing unordered pairs pointing to each other.

```
720   nodes           7,272   compatible pairs
```

Each node encodes one candidate double. Join nodes if their ends are disjoint and all four comparisons of endpoint records agree. The k partners of an actual rectangle necessarily form a clique in this graph.

A clique can fail further constraints. Only the implication from an actual graph to a clique is used.

# 16   Which cells lose their options

Fix a clique. At each cell keep the local records agreeing with every chosen endpoint. Then count the distinct source cells of surviving n=2 records pointing to the cell. Two records from the same source count only once.

A cell is live if it retains a local record or receives pointers from at least two sources. Count the remaining blocked cells by B. Enumerating all cliques by size, including the empty one, gives

```
k           0      1       2       3       4      5
cliques     1    720   7,272   7,272   1,980    144
```

A full cell with one extra partner sharing two or three cells necessarily has a local record. A nonfull cell incident to two doubles with full opposite ends has two sources, since they cannot share a full end. Neither kind can be blocked.

# 17   Clique size and blocked cells

No clique of size six occurs. For each k minimize B over all cliques. Even with our enlarged set of candidate records the bounds are

```
k ≤ 5       k ≥ 3  ⇒  B ≥ 4k − 7
```

For k equal to 3,4,5 the minimum numbers blocked are 5,9,18. Dark segments show these minima. Pale segments show the maximum live counts out of 36.

These extrema concern the candidate cliques. No realizing Moore graph has been constructed.

# 18   Checking the clique search

The program orders.py searches all 720 nodes. It removes one node at a time and recurses on its neighbours still in the pool. It visits the empty set and every intermediate clique. Blocked cells are recomputed by sets as in §16.

Lean uses a different representation. Root a nonempty clique at any member and swap axes if needed so its ends share a column. Translate one end to O. The other can be at row offset 2 or 3 since offset 4 can be reversed by swapping ends. Retain all 18 roots.

Add neighbours in increasing order, intersecting compatibility masks. A cell uses 48 bits. The low 32 encode its records. Six source groups occupy 2,2,2,2,4,4 bits, each nonempty group counted once.

Lean places the live indicator at the low bit of each lane. Reduction modulo 2⁴⁸−1 counts live cells exactly because all lane weights are congruent to one and the total is at most 36.

# 19   An identity for the partner count

Let A₀ be the sum of a over the 36 cells and V the sum of v. Let d count doubles other than the k full-ended ones. List the overlaps q for the m partners sharing at least three cells.

```
Q = Σ(q − 3)        S = 864 − A₀
2(k+d) + 3m + Q = 36 + A₀ − V
```

The second equation sums t+h by cells. S counts singletons. Substituting into the total partner count M yields

```
M = S + k + d + m
Δ = 2A₀ − d + V + Q
3M + Δ = 2,628 + k
```

Each double counted by d has at least one nonfull end. At a nonfull cell, t is at most 1+a, which is at most 2a. Hence d is at most 2A₀ and Δ is nonnegative.

# 20   Paying for blocked cells

Let g count incident doubles whose opposite end is full. At nonfull cells set c=g and b=t−g. At full cells put c=b=0. A double with one nonfull end contributes once to c. A double with two nonfull ends contributes twice to b.

```
2d = 2Σc + Σb
```

Define an indicator p. Set it to zero at full cells with t+h=1 and l=0, and at nonfull cells with g at least two. Else set it to one. By §16 every blocked cell has indicator one.

```
p + 4c + 2b ≤ 8a + 4v + l
```

At a full cell, spare capacity v or a large overlap l pays for p. At a nonfull cell c+b≤2a. Strict inequality leaves at least four units. If equality holds and c<2, then b is at least one, leaving two units.

# 21   Combining the bounds

For overlap q at least four, q≤4(q−3). Thus the sum of l is at most 4Q. Sum the cell inequalities of §20 and substitute the double endpoint count.

```
B + 4d ≤ 8A₀ + 4V + 4Q
B ≤ 4Δ
```

For k≤2 nonnegativity of Δ gives 3M≤2,630. For k≥3, §17 and integrality give 4Δ≥4k−7, hence Δ≥k−1. Thus

```
3M = 2,628 + k − Δ ≤ 2,629
```

Both cases give M at most 876. The other five sizes already have bound 750 by §4. The argument imposes neither equality at pentagons nor an upper bound on claw periods.

Two effects yield the improvement. The ends of a double must point to each other. Their simultaneous presence also removes options elsewhere.

# 22   A conditional global consequence

Now also assume that just three of the 55 external labels at every pentagon lie outside transpositions, and that no claw permutation has a cycle of length at least seven. In Study 887 this means L=871,416,000 and R=0.

Count rectangles separately by base. Let A be total area, D count area with weight three for three by five and two otherwise, and H sum area times partner count. With C the number of based cells, Study 887, §§18–22 gives

```
C = 290,472,000       28C ≤ D ≤ 3A
100D + 161A ≤ 4H + 2,800C
```

Hence 4H≥161A. Let Z count rectangles with at least 41 partners. The new cap limits how much each such rectangle can add beyond the baseline in H.

```
H ≤ 40A + 36(876−40)Z
120,384 Z ≥ A ≥ 2,711,072,000
Z ≥ 22,521
```

The previous floor was 22,360. Z counts rectangles. The Petersen count is still assumed zero throughout this branch.

# 23   Scope of the formal proofs

Lean 4.19.0 reports axiom dependencies for 43 theorems in P888.lean. Grid.noInner and simultaneous use local edge and permutation hypotheses. Repair checks the one-axis masks. Charges checks integer weights, all 5,250 choices and every ID load, proving at least fifteen deletions for lists meeting those choices.

Search checks the recursive search on 18 supplied root tables by kernel reduction. Loss proves the identity and ceiling on records for 36 cells. It proves the global implication from the stated input inequalities.

The graph-to-record arguments, reciprocal directions and symmetry reduction are given in the text. Programs regenerate choice tables from seeds and root tables from internal edges. Lean does not derive these inputs from the Moore graph definition. The earlier global inequalities are imported mathematically and are not reproved in this package.

# 24   Remaining compatibility questions

The intersection test of §6 does not specify permutations simultaneously for every exterior row. Once the edge from (r,c) to (u,t) is chosen, that row pair cannot send a different column to t or send t back to c. A next step is to combine these requirements for each exterior label.

A second gap concerns overlaps of three. We currently read their local states only where the singleton count reaches 24. The common cyclic order at all three sites has yet to be imposed jointly.

The cap 876 remains far above the conditional floor 41. The sample-specific 801 cannot replace the universal cap in the Petersen-free branch. This paper gives no global positive lower bound on Petersen counts.

After extracting the archive, the first command rechecks proofs and enumeration. The second also renders both PDFs and compares page digests.

```
sh replay.sh
PAGES=1 sh replay.sh
```
