# Completion obstructions for all-even tables

*Study 908   ·   Branch capacities and repeated coverage*

Zijia Zhang  ·  2027-01-02  ·  Working paper, not peer reviewed

Research, writing and formalization assisted by ChatGPT.

Study 907 constructed an all-even table without row transpositions. We exclude its completion. Even partial fillings of the 1,485 remaining matching blocks face the following restrictions.

```
Complete blocks retained                 ≤ 1,460
Undirected edges missing                 ≥ 1,372
Rows that must change for completion     ≥ 5
Shift errors if only five rows change    ≥ 126
```

A second all-even table passes the earlier aggregate error thresholds but falls short of the required capacity in four branches.

Finally we turn repeated coverage of same-colour nonedges into an upper bound on D, the total outside longest cycles. Positivity of the Petersen count remains open.

# 02   The completion problem

Start with a tree of depth two. The root meets 57 branches, each with 56 children. Pair the children of two branches A,B by equal labels. Each other branch gives a row permutation. A cell z=(c,x,y) of row c meets label x at A and label y at B, where y is the image of x in row c.

Require every directed nonloop arc x→y exactly once. This fixes all matchings touching A or B. The remaining blocks join pairs of the 55 row branches.

```
Vertices       1+57+57×56 = 3,250
Edges to add   1,485×56 = 83,160
```

Each block must be a matching. The whole graph must avoid triangles and squares. Filling every block makes all degrees 57. The radius-two tree at every vertex then contains 3,250 distinct vertices, giving a diameter-two Moore graph.

# 03   Three lists at a full cell

Call a cell full when it meets all 54 other rows. Read off the neighbours of z=(c,x,y) along added edges. If z is full, the three coordinate lists are

```
Rows       all row names except c
Tails      all labels except x,y
Heads      all labels except x,y
```

The first list follows from matching. A neighbour starting at x gives a triangle through A's label x. One starting at y gives a square through the matching between A and B. Two neighbours with a common tail give a square through z and a child at A. The argument for heads is symmetric. Length 54 exhausts both lists.

For any two-colouring of labels call an arc crossing if its ends have different colours. Since the last two lists contain the same labels, a full cell has an even number of crossing neighbours along added edges. Only this cell needs to be full.

# 04   The table from Study 907

Labels and row names have the form (i,y) with three-bit i and y modulo seven. Omit (0,0) from the row names. For row (a,t) put j=i XOR a. Its action is

```
(i,y) → (j,y+t)       i≤j
(i,y) → (j,y+1−t)     i>j
```

Call the XOR difference of the first coordinates the shift. It is constant a in each original row. The two endpoints determine a and t uniquely. Six nonidentity zero-shift rows have eight 7-cycles each. In each of the other 49 rows two steps increase the second coordinate by one, giving four 14-cycles. All rows are even permutations and lack transpositions.

The group-translation obstruction in Studies 493–494 already excludes full realization of this family. We restate the instance here, then quantify partial fillings and stability under row changes.

# 05   From one cell to 1,485 blocks

Suppose z has nonzero shift a. Colour the labels by a bit at which a is one. Exactly 28 rows consist entirely of crossing arcs, and 27 contain none. The row of z is crossing. If z were full, its row list would yield 27 crossing neighbours, contradicting §3.

Hence 49×56=2,744 cells each miss at least one neighbour. Each missing edge accounts for at most two deficits. Even allowing partial blocks, at least 1,372 edges are missing.

```
Added edges ≤ 83,160−1,372 = 81,788
Full blocks ≤ ⌊81,788/56⌋ = 1,460
```

Attainment is not claimed. At least 25 blocks are incomplete. They need not be completely empty.

# 06   Allowing any r rows to change

Fix the labels. Select r rows and redistribute their arcs among those rows in any way that leaves a table of permutations. At each tail the remaining set of heads is already determined by the unselected rows. The new rows need not be even.

A nonzero linear functional of the three bits splits the labels into halves of 28. Of the original rows 28 are predicted to cross, the others to stay. Let m selected rows have crossing prediction. The other 28−m crossing rows still cross everywhere.

At each tail exactly m arcs in the selected rows cross. Let p(c) count actual crossings of a selected row c. Thus

```
Σ p(c) = 56m
```

If m=0 or m=r, every row still has constant crossing status. The argument of §5 for this cut leaves at least 28×56 nonfull cells.

# 07   A single predicted crossing row

Suppose m=1. Fix any selected row c. Every full cell in it receives exactly 27 crossing neighbours from unchanged rows outside the selection. By §3 it needs at least one more from the other selected rows.

Two distinct clients cannot share this neighbour. They already have their branch vertex in common. Only 56−p(c) crossing cells are available in the other selected rows. If b(c) cells in c are nonfull, then

```
56−b(c) ≤ 56−p(c)
b(c) ≥ p(c)       Σ b(c) ≥ 56
```

This uses competition between cells of the same row. A witness for a full cell cannot be reused by another client in that row.

Consequently completion requires 2≤m<r for every nonzero functional.

# 08   No four-row repair suffices

Pad a smaller selection to four rows. Their original shifts a,b,c,d may repeat. Let k count the nonzero entries of this list. As the functional runs over the seven nonzero choices,

```
Σm = 4k
Σm(m−1) ≥ 2k(k−1)
```

Each nonzero shift is detected four times. Two different nonzero shifts are detected together twice, and equal ones four times. The second inequality counts ordered pairs.

If every m were two or three, the first equality would give k=4 with five twos and two threes. The left side of the second inequality would be 22 against a required 24. Lean also checks all 8⁴ ordered inputs directly.

Some cut therefore falls under §6 or §7, leaving at least 56 cells nonfull in any partial completion. At least five rows must change.

# 09   Charging errors to individual rows

Assume completion. For one cut let t count cells where predicted and actual crossing status differ and t(c) the count in row c.

Crossings in opposite directions balance in a permutation. Hence every t(c) is even. Actual and predicted total crossings agree, so the predicted crossing rows carry t/2 errors altogether, and t is a multiple of four.

Fix any predicted crossing row c. Each of its cells expects 27 crossing neighbours in the other rows. The actual count is even, so at least one neighbour is an error, and two clients in c cannot reuse it. Thus

```
t−t(c) ≥ 56
t/2 ≤ m(t−56)
```

For the second bound sum only over the m selected rows predicted to cross. The earlier aggregate test does not retain m. Section 7 gives m≥2.

# 10   From seven cuts to eight shifts

Let e count cells whose shift differs from the original shift of their row. Each is a changed permutation entry. Each nonzero difference vector is detected by four functionals, hence Σt=4e. The integer bounds in §9 give

```
m                  2     3    4 to 7    at least 8
minimum t         76    68      64         60
```

For instance m=2 gives t≥224/3, rounded up to a multiple of four. Every band satisfies t≥68−m and t≥80−4m. Summing with Σm≤4r gives

```
e ≥ max(105,119−r,140−4r)
r≤8   ⇒   e≥112
```

Equality at the old floor of 105 would involve at least 14 rows. Indeed each of the seven m values must be at least eight. Enlarging the selection by unchanged rows only weakens the bounds.

# 11   Separate bounds give 122

For r=5 each m is two, three or four. Substitution in §10 gives

```
t+16m ≥ 104+2m(m−1)
```

Let k count selected rows with nonzero original shift. Sum using both relations of §8 to obtain

```
4e ≥ 728−64k+4k(k−1) ≥ 488
```

The minimum is over 0≤k≤5. Hence e≥122. Direct enumeration of multisets of original shifts gives these necessary floors.

```
r     5    6    7    8    9   10   11   12   13   14
e   122  116  112  112  111  109  108  107  106  105
```

The code enumerates shift multiplicities, discards infeasible m values and applies §10. The extra unit at nine rows is reported as an independent computation. No floor is claimed attainable.

# 12   Charging the same row four times

With five rows and k≤4, §11 gives 4e≥520. Take k=5. Some cut p has m=4. Otherwise m(m−1)≤4m−6 gives a sum at most 38, against the required 40.

Let c be the one row predicted to stay. Its original nonzero shift a differs from all four others. The h shift errors of c are exactly its crossings for p. The other four rows lose h crossings in total, so tₚ=2h≥64.

Among the four cuts detecting a, each error of c registers twice by independence of a and the new shift. By §9 the four t values sum to at least 224+2h.

The remaining three cuts have total m equal to eight, two per other shift. Removing p leaves two values of two. Hence

```
4e ≥ (224+64) + 64 + 76 + 76 = 504
e ≥ 126
```

# 13   What equality at 126 requires

If e=126, every bound of §12 is tight. The cut isolating c has t=64. The other two cuts missing a have t=76. Each cut detecting a satisfies t−t(c)=56. Each cell in c therefore sees exactly one error in another row for each of those four cuts.

Here is a matrix attaining these marginal bounds. Original shifts index rows and actual shifts index columns, both in order 3,4,5,6,7.

```
24    4    8    8   12
 8   36    0   12    0
 8    9   33    3    3
 8    1    9   29    9
 8    6    6    4   32
```

All margins equal 56. The seven t values in binary dot-product order are 68,68,76,64,76,76,76. The off-diagonal sum is 126. No permutations or matchings are asserted. The four witnesses at a client may overlap.

# 14   Equality forces 38 disjoint two-step paths

Fix c as in §12. Take actual shift XOR original shift at each cell. A client in c sees one error in each cut detecting a. Among its four neighbours in other selected rows, let u count differences equal to a and v other nonzero differences. These register in four and two cuts respectively. Thus

```
4u+2v=4         (u,v)=(1,0) or (0,2)
```

In the second case the two differences sum to a under XOR. Actual neighbour shifts sum to zero by §3. Predicted shifts sum to a since the original rows sum to zero and c is omitted.

The 56 clients receive all 126−32=94 outside errors exactly once by perfect matching. Hence 18 clients receive one and 38 receive two. The latter give 38 vertex-disjoint two-step paths. Their paired endpoints differ in row, tail and head and cannot be adjacent by the short-cycle prohibitions.

# 15   A second all-even table

Encode labels by 7i+y. Replace only rows 1,7,14,28 of §4. In each word the digits at tails 0 through 55 select the old images from those four rows, denoted by 0,1,2,4 respectively.

```
11210401441044041410402120442440240210224020244240042144
00402210020110112141211242011101021102001111421411114011
24024044102401404004124404104214412041440442012124421400
42141122214222220222040011220022104424112204100002200222
```

Each column permutes the four digits. Following the images gives the cycle partitions in order

```
(10,10,12,24)    (21,35)    (13,43)    (21,35)
```

Five unchanged rows have eight 7-cycles each and 46 have four 14-cycles each. All rows are even without transpositions. The 3,250-vertex partial graph has no triangles or squares by direct check. Removing one longest cycle per row leaves 2,264 positions, compared with 2,352 originally. Both counts are local.

# 16   Four separate shortages

Counting digits in §15 gives the matrix N with columns in order 0,1,2,4.

```
14   10   12   20
14   26   10    6
14   10   10   22
14   10   24    8
```

Test the three coordinate bits separately. Each has exactly one selected original crossing row, so m=1. By §7 each new row has at least as many nonfull cells as the corresponding entry. A vacancy might explain several cuts, so take the maximum of the last three entries separately in each row.

```
Nonfull cells ≥ 20+26+22+24 = 92
Missing edges ≥ 46
```

One incomplete block can affect only two rows. Four distinct rows have vacancies. At least two blocks are incomplete, so at most 1,483 are full. Section 8 already excludes completion. These row bounds locate the shortages.

# 17   No nonconstant additive relation

In any abelian group suppose f(x)+g(y)+h(c)=0 on all cells. Subtract the unchanged rows (0,2) and (0,3). The one-step increment of g is the same z in every block. Therefore

```
7z=0      g(i,s)=gᵢ+s z      f(i,s)=fᵢ−s z
```

For nonzero a, subtract rows (a,2) and (a,3). The increment is z towards a larger block and −z towards a smaller one. Thus 2z=0 and z=0.

A zero-shift row makes fᵢ+gᵢ constant. Every shift has an unchanged row, so the increment L(a) of g under a is independent of i and additive in a. A new row uses 0,1,2,4 together, giving the same increment on zero and a basis. Thus L vanishes and each function is constant.

This removes the additive obstruction of this kind in Study 493. The shortages in §16 persist.

# 18   Every balanced cut costs at least 60

Choose any balanced colouring of the 56 labels and any 28 predicted crossing rows. If some original block is mixed, all 51 unchanged rows make at least two mistakes each. Indeed, a perfect prediction would preserve or reverse colour everywhere. A zero-shift row cycles each block of seven, forcing preservation and constancy. Squaring a nonzero-shift row gives constancy too. Every error count is even, giving at least 102.

Otherwise four of eight blocks have each colour. Check the 70 balanced masks among 256. Unless affine, at least six shifts have mixed crossing status. Each has at least six unchanged rows, each costing at least 14 since blocks in a pair have the same crossing status. This costs at least 504.

For affine colours, complementation leaves seven nonzero linear forms. The minima for masks 1 through 7 are

```
60     64     84     68     96     96     84
```

# 19   Exact error under regrouping

For an affine cut detecting m of 1,2,4, there are 28−m unchanged crossing rows. Predict crossing on rows with the largest actual counts. Add the detected columns of N and let s sum the largest m resulting entries. The optimum is 112m−2s, giving §18.

Regroup labels into eight classes of seven. Assign predicted shifts to rows with multiplicities six for zero and seven otherwise. All seven cuts are balanced and distinct up to complement since every class occurs. Each affine cut can occur only once. Any other costs at least 102, more than every affine minimum. Therefore

```
4e ≥ 60+64+84+68+96+96+84 = 552
```

Keep the classes and exchange the predictions of rows 14 and 28. This attains 224−(14+26+22+24)=138 errors, down from 166. Both aggregate floors 60 and 105 from Study 496 are met. Those floors alone miss the obstruction of §16.

# 20   Same-colour nonedges in the whole graph

Assume a complete degree-57 Moore graph of diameter two. Write A for its adjacency matrix and J for the all-ones matrix. Each unordered nonedge and its unique common neighbour specify a table. There are T=5,187,000 tables. Write x(q) for the odd row count at table q and K for the number with odd x.

Put x modulo two on the nonedges of a symmetric matrix C, zero elsewhere. Use U for the even row count modulo two. Set B=I+A and M=J−I−A. Work modulo two.

```
U=M+C     C=AC+CA     AM=MA=0     M²=M
```

Use Study 905 §§4–12 for the mark identity and A²=56I−A+J for the matrix laws. Thus MCM=0 and MUM=M.

Each even triple through a fixed branch contributes twice to its local degree. All U row sums are even. Without switching, the colour column BU1 of Study 907 vanishes. All vertices have the same colour. Since JU=UJ=0, BUB=M.

# 21   Accounting for repeats

Take U over the integers with entries zero or one. Order each unordered nonedge i,j once and put n=(BUB)ᵢⱼ. It counts directed U edges from the closed neighbourhood of i to that of j. It is odd by §20. Keep one witness and count the rest in pairs.

```
R = Σ (n−1)/2
BMB = (57I+A+J)M
```

Over the integers AM=56(J−I) and JM=3192J, so BMB has value 57+56+3192=3305 on nonedges. Reversing the count gives 3305 hits per undirected U edge. Ordering each nonedge once cancels the two directions of the edge. There are T−K edges. Thus

```
2R+T = 3305(T−K)
H = 8,568,924,000−R        2H = 3305K
```

Here H is the deficit from the arithmetic ceiling, distinct from the earlier orbit statistic. More repeats weaken the deduction from H. In this unswitched count R encodes exactly K.

# 22   Recovering odd triples from two moments

Choose three unordered branches at a root. Going around their matchings defines a permutation up to conjugation and inversion. Odd and even counts O,E sum to Q=3,250×29,260=95,095,000. Let F count rooted four-sets of branches with all four faces odd.

```
Σx = 3O          Σx² = 57O+8F
```

An odd triple occurs in three tables. Sum x on its three pairs. The triple contributes three. For each fourth branch the four face signs multiply to +1 because each matching occurs twice. Thus one or three other faces are odd. Each of 54 extensions adds one, with two extra for an all-odd set, entered through four faces.

The function g below is nonnegative. It equals (x−1)(55−x) for odd x and x(56−x) otherwise. Substitution gives

```
g(x) = 56x−x²−55(x mod 2)    G = Σg(x)+8F
111O = 55K+G
366855 O = 110H+3305G
```

# 23   Positions outside longest cycles

Every triple permutation is fixed-point-free by absence of triangles. Write b for the longest cycle length and f for the number of transpositions. Sum over even triples only, once per triple.

```
D = Σ(56−b)       Y = Σ max(0,b−4)
```

For b≥4 the summands add to 52. For b=3 write 56=2f+3l. Zero transpositions are impossible. One would give 18 triples of positions and 19 cycles altogether, an odd permutation. Hence f≥2. For b=2 we have f=28. In all cases

```
2(56−b)+2 max(0,b−4) ≤ 104+f
```

Let P count Petersen vertex sets. A transposition yields the root, three branches and six children forming a Petersen graph. Each copy recovers one such transposition at each of its ten roots, as in Study 904 §2. Summing f over all triples gives 10P. Therefore D+Y≤52E+5P and D≤54E.

# 24   The upper bound and its limitation

Substitute §22 for the whole graph.

```
D+Y+52(110H+3305G)/366855 ≤ 4,944,940,000+5P
D ≤ 5,135,130,000
```

If P=0, drop 5P on the right. Every even permutation then has at least two cycles, all of length at least three. Thus 3E≤D and b≤53. Using E≥50,300 from Study 907 gives

```
150,900 ≤ 3E ≤ D ≤ 52E−Y
```

Since Y≤49E, this upper bound never falls below 3E. Even exact R and G recover only O. Locally, 53+3 realizes the lower endpoint and fourteen 4-cycles give 52 outside a longest cycle. These are cycle partitions, with no claim of global realization.

Consequently these totals do not prove P≥1. Compatibility among tables or among cells of the same row must supply information discarded by the totals.

# 25   Scope of verification

Lean 4.19.0 reports dependencies for 147 theorems, 63 new. Star derives local parity from adjacency, short-cycle rules and a full neighbour list at named cells. Repair proves nonreuse of donors and checks four-row classification. Costs and Joint prove the bound 126 and the 18/38 equality counts given cut data and shared charges.

Trade and Cuts check the row replacement, cycles, mask classification and numerical certificates. Repeat derives the row and summed bounds and recovery identities from the census and supplied incidence equations.

Building the records from a general graph, deriving the cut data, the abelian argument, optimality under relabelling and the global matrix double counts use written proofs. There is no end-to-end formalization from the definition of a Moore graph.

Independent code checks both partial graphs, five-shift multisets, cut costs and 37,780 cycle partitions for even derangements. Reproduction instructions, references and logs accompany this study.
