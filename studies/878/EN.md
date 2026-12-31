# Two fifteens at a shared receiving edge

*Study 878   ·   Row and column matchings*

Zijia Zhang  ·  2027-01-01  ·  Working paper, not peer reviewed

Research, writing and formalization assisted by ChatGPT.

Let G be a hypothetical Moore graph of degree 57 and diameter two. Fix an open flip component and a pentagon it uses. If two edges of weight 15 meet the same edge at their long ends, the receiving edge has weight at least 39.

## Main result

Study 877 gave 36. We show that extra neighbours of two specific cells must lie outside both sets of five indices. Comparing row and column permutations then excludes 36, 37 and 38.

## Global consequence

Let P count Petersen copies and I count incidences of components with their support edges.

```
2,400 I ≤ 1,139,812,128,000 + 33,840 P
```

We neither require nor exclude a pair of fifteens. Positivity of P remains open.

# 02   Objects and counting conventions

G has 3,250 vertices and 92,625 edges. It has no triangles or quadrangles. Any distinct nonadjacent vertices have a unique common neighbour.

Add the common neighbour of each opposite pair on a hexagon to form a nine-point state. A flip replaces one added point by the common neighbour of the other two. By Study 872 each Petersen copy gives one closed component of ten states. The remaining components are open.

The support of a component is the union of the vertices and edges in its states. Each edge contributes to I once for each component using it. A Petersen copy is counted once by its ten vertices. Closed components contribute 15P incidences.

At each vertex of a pentagon H its 55 neighbours off H are labels. Perfect matching in star order gives a permutation after a lap. Each orbit has a flip component called its colour. Fixed labels correspond to Petersen copies through H.

# 03   Rules of a base table

At a base ab the other neighbours of a are rows and the other neighbours of b are columns. Cell (i,j) is their common neighbour and represents the pentagon a,i,(i,j),j,b. Any pair of rows, or of columns, has a unique perfect matching.

By Study 873, Sections 3–7, a host edge between cells has a definite colour. Fix an open colour K. Its weight w counts its undirected grid edges. The cell degree d in K counts labels of that colour on the pentagon and is invariant under a change of base. A positive degree is at least two.

In a match from row i to row r write the edge from (i,j) to (r,s) as an arc from j to s. The part in K consists of whole permutation cycles, each of length at least three. A nonempty match in K is a link. Its weight is the sum of these lengths.

At row i the outgoing arcs are distinct and closed under reversal by the predecessor on the column pair. They give both directions of a simple undirected graph. The row total is its degree sum, also the sum of incident link weights.

```
Σ row totals = 2w       active totals ≥ 6, even
```

# 04   Aligning two tables of weight fifteen

Take H=a,A,x,B,b with w(aA)=w(bB)=15 in K and long ends a and b. Hereafter w without an argument is the weight at ab in K. Row 0 is A, column 0 is B and (0,0) is x.

By Study 874, Section 8, each fifteen has three rows and five columns, with the three forward matches adding one. Rebase as in Study 877, Sections 7–8. Choose indices modulo five at ab so the two neighbours of x in K are (1,1) and (4,4).

The first two lines below are edges of K. The last line gives host edges. Only the five original indices are taken modulo five. External indices start at 5.

```
(4,j) → (0,j+1) → (1,j+2)
(i,4) → (i+1,0) → (i+2,1)
(1,j) — (4,j+2)      (i,1) — (i+2,4)
```

The last line comes from the third pair of the original rows. Its offset is −3, hence two modulo five. Row 0 and column 0 each have exactly five cells of degree two in K and are exhausted.

# 05   Two crossing cells

Put T=(1,4) and U=(4,1). They are adjacent in the host. Neither family in the last line of Section 4 has colour K. Each is a five-cycle, so one edge in K would force all five, exceeding the budget in row 0 or column 0.

T has neighbours (0,3) and (2,0) in K. By Study 877, Sections 10–11, the permutation from row 1 to row 2 has the following successive steps, with X external.

```
X → 4 → 0 → 1
```

The arc X to 4 has a reverse, so T has at least one further neighbour in K. Negating both indices gives the same conclusion for U.

Negation acts on the original indices of both coordinates. External positions can be renamed independently. Transposition exchanges rows and columns and preserves Section 4.

# 06   Escape in both coordinates

Take any further neighbour (r,c) of T in K. Matching uniqueness excludes rows 0 and 2. Row 1 is impossible. Its match in row 4 is TU of a different colour.

If r=3, the link from row 1 to row 3 uses column 4, so a step must enter 4. But the only neighbour of (3,4) in row 1 is (1,1), excluded by Section 5. Hence r is external. Transposing and negating gives the same result for c.

The argument also holds for U. Their sets of extra neighbours are disjoint since a common neighbour of T and U would give a triangle.

```
T — U       T — (r,X)       U — (s,Y)
r,s,X,Y ≥ 5                (r,X) ≠ (s,Y)
```

# 07   The external row budget

Let E be the sum of the external row totals. Two or more such rows cost at least twelve. If there is just one, call it t. The transposed escapes of Section 5 use columns 1,2,3,4 in this row.

```
(t,1) — (4,2)       (t,4) — (1,3)
```

Section 6 gives two further, distinct external columns. Six cells of degree at least two again cost at least twelve. The transpose gives the same bound on the external column total.

If E=12 with two rows, each has two links of weight three. With one row all six active cells have degree two. Its column graph consists of one hexagon or two triangles.

Each directed circuit of that graph is assigned as a whole to one partner row. Walking a permutation cycle without reversing immediately gives just one continuation at a vertex of degree two.

# 08   Divisibility at twelve darts

If there is a hexagon, the two directions go to rows 4 and 1. Let p be the permutation from t to 4. The link to 1 uses its inverse. Section 7 gives

```
p(1) = 2       p(3) = 4.
```

If p(2)=3 then (1,1) reaches (4,3) via (t,2), forming a triangle with their prescribed edge. If p(4)=1 then U has a second neighbour in column 4. If the square of p sends 4 to 1, then T and U share (t,p(4)).

In the circular order there must be at least one position strictly between 2 and 3 and at least two strictly between 4 and 1. Only two positions remain. The finite proof codes these two by 0 and 5.

Thus at E equal to twelve the total link weight from each indexed row to external rows is a multiple of three.

# 09   Row totals at small weights

Suppose w≤38. Call 1 and 4 the outer rows and 2 and 3 the inner rows. Outer rows are indexed, distinct from external rows. All counts below are in K.

By Study 877, Sections 13–15, each outer row costs at least fourteen and each inner row at least ten. Orient the three links in order.

```
1 → 2 → 3 → 4
```

Each link contains the steps from 4 to 0 to 1 in the columns. It cannot return immediately to 4 by the prescribed match in Section 4. Each weight is at least four.

At an inner row with just two links the incoming and outgoing permutations agree. Each incoming arc needs its reverse and its own link has no transposition. At a total of ten there is no room for a third link, so the propagated permutation is a five-cycle.

Row 0 costs ten. First bound the sum of the external totals.

```
E ≤ 76 − 10 − 28 − 20 = 18
```

The displayed estimate alone still allows three. The next section rules out equality, giving E≤16.

# 10   Two tens cannot coexist

If both inner totals equal ten, all three links propagate the same five-cycle. Section 5 and its reflection put it in the form

```
4 → 0 → 1 → Y → X → 4
```

Here X and Y are distinct external columns. The column link from X to 4 uses the row sequence 1 to 2 to 3 to 4. It cannot close at 1 because (1,4) is already matched to (4,1). The next step cannot repeat 2 or 3 or use the exhausted row 0.

Thus X has at least five active cells, and by reflection so does Y. External columns cost at least twenty, contradicting eighteen in Section 9.

The two inner totals sum to at least twenty-two. Now E≤16 and likewise after transposition. Rows 1 and 4 have no link in K. The five indexed columns were excluded in Section 5 and at most two more cannot support a cycle.

# 11   An outer row of total fourteen

Call an outer row or column tight at fourteen. Suppose row 1 is tight. Its column graph has seven edges, including a pentagon from row 0. The external vertex X from Section 5 needs degree at least two. The last two edges join X to 4 and another index k. Column 0 is full, so k is 1, 2 or 3.

Remove the arcs going to row 0. The remaining arcs split into the two directed cycles below. After reaching 1 the walk follows the original pentagon until k, the only exit to X. Continuing to 4 would repeat 4 before closing.

```
row 2      X, 4, 0, 1, …, k
row r      k, …, 3, 4, X
```

The second circuit uses the arc from 4 to X, so r is external by Section 6. All its arcs go to the same row because just one circuit remains. The two weights are k+3 and 6−k.

# 12   Two tight lines at one crossing

Suppose row 1 and column 4 are tight. Transpose and negate Section 11 to read column 4, with exit h. Each reading gives T just one extra neighbour, so they specify the same (r,X). Code the external row and column separately by 5.

The table gives shortest forbidden cycle lengths, with rows indexed by k and columns by h.

```
k / h       1       2       3
  1         3       3       4
  2         3       4       4
  3         4       4       3
```

For example at k=h=2 the cells (1,2) and (3,4) have common neighbours (2,5) and (5,3). The next section gives witnesses for the other eight cases.

# 13   Witnesses for the other eight cases

Write cells as two digits, row first. Each walk closes at its first cell.

```
k     h        cycle
1     1,2      11   25   34   11
2     1        44   53   12   44
1,2   3        12   53   24   01   12
3     1,2      13   25   34   40   13
3     3        13   25   54   13
```

In the last row the row rule gives 13 to 25 and 13 to 54, while the column rule gives 54 to 25. All edges come from Sections 4 and 11. No match between unspecified cells is needed.

Hence row 1 and column 4 cannot both be tight. The same holds for row 4 and column 1.

# 14   Tight lines of the same sign

If each direction contains a tight line, Section 13 makes it unique in each direction and of the same sign. Reflect if necessary so row 1 and column 1 are tight.

Neither exit can be 1. Suppose first that the row exit is 1. The row rule gives (1,1) the neighbour (2,X) in row 2. If the column exit exceeds 1 it also requires (2,2), violating uniqueness.

If both exits are 1, compare the two readings at (1,1). The neighbour in row 2 and the one in column 2 must agree in the two readings. This aligns the external column X and row r. The two rules then assign (r,X) as a neighbour to both T and U, contrary to Section 6.

Only k equal to 2 or 3 remains for the same sign.

# 15   Accounting for every row link

Let a,m,b be the three link weights along 1,2,3,4. Write s,t for totals on 1,4 and d,u for totals on 2,3. Let z link 2 to 4 and y link 3 to 1. Write g,e,f,h for weights from 1,2,3,4 to external rows.

```
s = 5+a+y+g         t = 5+b+z+h
d = a+m+z+e         u = b+m+y+f
2w = 10+s+t+d+u+E
s,t ≥ 14     d,u ≥ 10     d+u ≥ 22     E ≥ 12
```

All row totals are even. By Section 6 both g and h are at least three. If z+e vanishes then a=m. Otherwise z+e is at least three. Likewise on the other side.

If d=10 then a=m=5 and z=e=0. At d=12 with m=5 we get a=4. At d=12 with either m or a equal to six both are six and z=e=0. These follow from the equations and the lower bound four on each chain link.

# 16   Reducing the budgets to two cases

If one direction has no tight line, use it as the row direction. Then s,t are at least sixteen. The budget of 76 forces both to be sixteen, E=12 and inner totals ten and twelve. Take d=10, giving m=5, b=4, z=0 and h=7, contrary to divisibility by three in Section 8.

We may thus use Section 14 with s=14, t≥16 and a equal to five or six. Section 11 gives a+g=9.

If E≥14 then E=14 with inner totals ten and twelve. Taking u=10 would give a=4, so d=10 and the first case below follows.

At E=12 divisibility gives a=6 and d≥12. At d=12 we would have m=6, hence u=12, b=6 and z=0. Then t=16 gives h=5, impossible. This leaves d=14 and u=10.

```
case    E    a    d    u    g    h
A      14    5   10   12    4    7
B      12    6   14   10    3    3 or 6
```

# 17   A triangle in case A

With one external row h=7 would require seven distinct active columns there. Column 0 is unavailable, leaving just four indexed and at most two external columns.

At E=14 two external rows must cost six and eight. The former has links of weights three and three. The latter has at most four active cells, so its links weigh four and four.

Row 1 sends its four units to the row r of total eight. Row 4 also sends four of its seven to r. Row r has just two links. From 1 through r to 4 the same permutation repeats.

Here k=2 and the second cycle of Section 11 reads 2,3,4,X. Its first two steps make a triangle with the prescribed edge in Section 4.

```
(1,2) — (r,3) — (4,4) — (1,2)
```

# 18   More arcs are needed in case B

Here k=3 and inner row 3 costs ten. The cycles from 1 to 2 and from 2 to 3 respectively are

```
P     4 → 0 → 1 → 2 → 3 → X → 4
Q     4 → 0 → 1 → Y → Z → 4.
```

The second cycle agrees with the one from 3 to 4. By reflecting Section 5, Y is external. The cycles share the first two arcs. Of the remaining arcs only the last can coincide, when X=Z.

At row 2 incoming arcs are reversed and outgoing arcs retain their orientation. Opposite arcs in P and Q would duplicate an outgoing arc. Thus the column graph needs at least 6+5−3 undirected edges. Its total is at least sixteen, contradicting d=14.

This excludes both cases and proves the local bound.

```
(15,15)   ⇒   w(ab) ≥ 39
```

# 19   Effect on the old equality patterns

The 394-point patterns in Study 876 all have two twelves and a pair of fifteens or eighteens meeting ab at their long ends. Study 877, Sections 5–13, excludes mixed contact. Two eighteens require at least 38 on the receiver and give only 374 under the old rules.

Two fifteens can still earn 394 on the old scale even at 39 or above because the old rate is flat from 36 onwards. Raising the lower bound does not exclude the configuration.

A receiver of weight at least 39 can be paid just 31 per label while retaining 2,400 per incidence. The same rate at 38 would fall short by 44.

```
78 × 31 = 2,418         76 × 31 = 2,356
```

The two long orbits of Study 877, Section 17, still occur. They cannot be counted as fixed labels.

# 20   Marks at short ends

Return to an arbitrary open colour and base. Positive weights below 20 are light. We use Study 874, Sections 5–13, and Study 877, Sections 18–20, for the classification and pentagon constraints.

```
w      short     long    next weight at long end
12       3         4          12 or ≥24
15       3         5             ≥25
18       3         6             ≥24
```

Mark a row when the adjacent edge it represents weighs 12 and touches the base at its short end. Do the same for columns. Before rebasing this is one column position of a three-by-four table with precisely three degree-two cells. After rebasing these exhaust the row.

Each marked line thus has six labels and two links of weight three. Marked rows cannot be linked, as their common claw would give two twelves meeting at short ends. A marked row and column cannot meet in an active cell either, as the two twelves would be separated on the pentagon, contrary to Study 877, Section 19.

# 21   At most four marks at weight 22

Let u and v count marked rows and columns. The links charged by different marks on the same side are disjoint. Thus 6u and 6v are at most w. Each count is at most three for weights 22 and 23.

Suppose w=22 and u=3. Beyond six links of weight three there is just one link of weight four between two unmarked rows. Each active unmarked row must have an even number of marked neighbours. By simplicity and positive degree it has exactly two. There are three unmarked rows. In the PDF, M denotes a marked row and the dashed link weighs four.

Removing the four-link leaves one alternating hexagon. A simple two-regular bipartite graph has cycles of length at least four. The permutation propagates unchanged along each path whose internal vertices have degree two in the original link graph.

At one end of the four-link the two triangles have six arcs. Exactly one reverse pair cancels internally, leaving four arcs to balance the four-cycle. The triangles therefore share at least two symbols and together use at most four column indices.

# 22   Counting marks on both sides

Both paths round the hexagon of Section 21 start at that endpoint and end at the other end of the four-link. All internal rows have two links. Hence all active columns are among those at most four symbols.

A marked row uses three distinct unmarked columns, so v is at most one. Transpose if v=3. If neither count exceeds two, add them directly.

```
w = 22     ⇒     u+v ≤ 4
w = 23     ⇒     u+v ≤ 6
```

Pay 50 at marked positions and 60 elsewhere in these tables. Section 20 ensures no label is discounted twice.

```
44 × 60 − 4 × 6 × 10 = 2,400
46 × 60 − 6 × 6 × 10 = 2,400
```

# 23   Allocation on cyclic tables

Weights 15 and 18 give three by five and three by six. Weight 21 must be three by seven by Study 875, Sections 15–17, and Study 877, Section 20. Only the columns at the short end can meet a twelve since the long period exceeds four.

Marked columns are independent on the column cycle. Thus the three tables have at most two, three and three marks respectively. Each column carries six labels.

```
w     marked    other    minimum
15       64       91      2,406
18       50       84      2,412
21       52       61      2,400
```

For instance at 15 the worst distribution has two columns paid 64 and three paid 91. This still exceeds the required 2,400 by six.

# 24   A deduction on the receiver

Also flag a run of three edges consisting of a twelve, a fifteen and a receiver in that order. The long end of the fifteen faces the receiver. Deduct six per such label on receivers of weight 25 through 27.

By Study 877, Section 22, each source of weight 15 on one side supplies an entire row of five cells, hence ten labels, of which at most four are marked. Each grid edge can support at most one source label at that end.

There are at most two sources and eight deductions per end. They cannot charge the same label from both ends since two fifteens force weight at least 39.

```
2 × 25 × 50 − 2 × 8 × 6 = 2,404
```

Above this range use the flat rates on the next page.

# 25   Scoring all open labels

Use the weight of the given colour to score each open label. The middle column applies to Section 20 marks, except at 25 through 27 where it uses Section 24 instead. A dash means the rate is flat.

```
weight          reduced     ordinary
12                 —           100
15                64            91
18                50            84
20                 —            60
21                52            61
22, 23            50            60
24                 —            50
25–27             44            50
28–29              —            43
30–35              —            40
36–38              —            34
≥39                —            31
```

Each table has 2w labels. Multiply for a flat rate and use Sections 22–24 for the other cases. Each open incidence earns at least 2,400.

# 26   Two twelves on a pentagon

Fix a label in a transposition. By Study 877, Section 19, there are at most two twelves. If both occur, they share a long end x. Write the pentagon a,A,x,B,b with twelves at xA and xB. The receiver ab weighs at least 22.

Each side Aa or Bb scores 64 for a fifteen, 52 for a twenty-one and at most 50 otherwise. Neither type of twenty can touch a light and short-end marks apply. See Study 877, Section 25.

With two fifteens the receiver earns 31. A twenty-one forces at least 28 there by Study 877, Section 20. One fifteen without a twenty-one leaves at most 44 on the receiver.

```
200 + 64 + 64 + 31 = 359
200 + 64 + 52 + 43 = 359
200 + 64 + 50 + 44 = 358
200 + 50 + 50 + 60 = 360
```

The second line also bounds a twenty-one without a fifteen. The last covers the remaining cases.

# 27   One or no twelve

For a unique twelve xA with long end x, the edge xB weighs at least 24 and ab at least 22. Only Aa and Bb can be further lights. Heavy edges score at most 61 and a heavy Aa at most 52.

In order of no further light, only Aa, only Bb, and both, the bounds are

```
100 + 4 × 61             = 344
100 + 64 + 3 × 61        = 347
100 + 91 + 52 + 50 + 61  = 354
100 + 64 + 91 + 2 × 50   = 355.
```

The last line uses the long end of Aa facing ab. With no twelve each light needs a heavy at its long end. A shared receiver then weighs at least 38 and scores at most 34.

Zero or one light earns at most 335. Two earn at most 343 with separate receivers or 338 if shared. With three, at least one of the two heavy edges receives twice. More lights would run out of heavy endpoints.

```
3 × 91 + 50 + 34 = 357
```

# 28   A global incidence bound

Choose one label group per pentagon. Let f,b,l count fixed labels, labels in transpositions and labels on longer orbits. Write Q for the open score over all five bases. Each transposition label earns at most 360. Longer orbits require cell degree at least three, excluding weights 12,15,18,21. Each earns at most 60 per base.

```
f+b+l = 55        b even        l = 0 or l ≥ 3
Q ≤ 360b + 300l          Q + 180f ≤ 19,620
```

If f=0 then l is odd and at least three. For positive f use 360(55−f). Each host edge belongs to 56² pentagons. Each Petersen copy contains twelve pentagons.

Study 873, Section 5, identifies the table and pentagon counts. Marks depend only on the pentagon, colour and neighbouring edges, so they agree in both counts.

```
H = 92,625 × 56² / 5 = 58,094,400
2,400(I−15P) + 180 × 12P ≤ 19,620 H
2,400 I ≤ 1,139,812,128,000 + 33,840 P
```

# 29   Keeping the three-cycle hit count

Retain M from Study 876. Count a starting pentagon once when f=0 and l=3 and the sole triple reaches a transposition on another pentagon within three switches on one fixed base. Write δ for the indicator.

If such a triple misses, at most two edges weigh 30 and the others weigh at least 36 by Study 876, Sections 8–12. Each triple label earns at most 182.

When f=0 and l=5 all five labels lie in a five-cycle. Weights 20, 22 and 23 have degree at most four by Study 877, Section 29. A five-cycle thus earns at most 50 per base. Use Section 28 for l at least seven.

```
52 × 360 + 3 × 182 = 19,266
50 × 360 + 5 × 250 = 19,250
48 × 360 + 7 × 300 = 19,380
Q ≤ 19,380 + 60f + 240δ
```

For positive f the bound 360(55−f) suffices. Restoring closed components gives

```
2,400 I ≤ 1,125,869,472,000 + 36,720 P + 240 M
```

# 30   Sufficient conditions for a copy

Round each expression up and take the maximum with zero for a lower bound on P.

```
(2,400 I − 1,139,812,128,000) / 33,840
(2,400 I − 1,125,869,472,000 − 240 M) / 36,720
```

With no Petersen copies, the following are necessary.

```
I ≤ 474,921,720
M = 0              ⇒    I ≤ 469,112,280
I ≥ 474,000,000    ⇒    M ≥ 48,877,200
```

The first cap is 5,373,732 below the previous 480,295,452. The second additionally requires M=0. A hit only connects two orbits in one component. It does not count a copy.

We have not proved that I reaches 474,921,721. Even the required large weight at a shared receiver does not by itself give a fixed label.

# 31   Two independent calculations

The script examples.py inserts just the prescribed edges of Section 4 and the tight lines and checks common neighbours pairwise. All nine opposite cases give triangles or quadrangles. For equal signs an exit of 1 still fails when external indices are chosen independently.

The script also enumerates row data from Section 15 using Sections 8 and 10 and accounting for links within the external rows. Before choosing the final orientation it leaves zero, one and fourteen records for 36,37,38 respectively. After orientation just three at 38 remain.

```
case    z   e    y   f
A       0   0    0   3
B       0   3    0   0
B       3   0    0   0
```

The script check.py tests the 3,3,4 arc balance used for marks and enumerates 759,375 five-edge words. The relaxation retains 203,474 and gives 360 to 45 of them. Equality in a score rule does not certify a host embedding.

# 32   Scope of verification

P878.lean uses Std with Lean 4.19.0. Axiom reports cover all 33 theorems. The audit accepts only propositional extensionality, choice and quotient soundness.

Frame checks escape, the six-cycle restriction and the nine short-cycle witnesses on the specified coordinates. Budget derives the remaining cases and cutoff on explicit row records and checks the triangle and arc intersection used in the final exclusions.

Price treats the mark and scoring inequalities. Global sums pentagon and open incidence records to obtain both global bounds and the integer thresholds.

The paper provides the passage from a Moore graph to these inputs. This includes rebasing, axis alignment, orbit and row accounting, extraction of witnesses from tight lines, application of the two obstructions to the records, mark geometry and the sum identities. The development is not end-to-end from the Moore axioms.

# 33   The boundary at thirty-nine

If two fifteens share a receiver its weight is at least 39. The earlier score table still permits 394. Under the new allocation this pattern earns at most 359, below the current ceiling of 360.

For w=39 the initial external allowance rises from eighteen to twenty. If both inner rows cost ten, Section 10 forces external columns to cost at least twenty. Only 10+28+20 remains in the column direction, forcing both inner columns to cost ten. Study 877, Section 15 then requires both outer columns to cost at least sixteen, impossible.

Three external positions and loose outer lines require further analysis. Attainability of 39 and the existence or nonexistence of a degree-57 Moore graph remain unresolved.

## Inputs from the series

Study 872, Sections 2–4 and 10–13. Study 873, Sections 3–7. Study 874, Sections 5–13. Study 875, Sections 15–18. Study 876, Sections 8–12. Study 877, Sections 4–29.
