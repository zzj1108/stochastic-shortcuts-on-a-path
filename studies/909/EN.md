# Pair obstructions for five-row completion

*Study 909   ·   Raising the shift bound from 126 to 129*

Zijia Zhang  ·  2027-01-03  ·  Working paper, not peer reviewed

Research, writing and formalization assisted by ChatGPT.

Study 908 obtained a lower bound of 126 shift errors for changes confined to five rows. Equality forced 38 vertex-disjoint paths of length two through one row. We prove that this configuration is incompatible with completion.

```
Required pairs across rows          384
At most adjacent                     16
At most via a common neighbour      336
Shortfall at least                   32
```

A binary partition lemma for arbitrary matching tables gives the obstruction. Pairing four tests then raises the five-row bound to 129. We also give five necessary profiles for four mixed rows and rule out one matrix attaining 129 in an aggregate test. The general case of equality at 129 remains open.

# 02   Tables and completion

Work with a degree-57 Moore graph of diameter two and girth five. The 57 neighbours of a root are branches, each with 56 children. The radius-two tree covers 3,250 vertices. Short-cycle exclusion and degree give a perfect matching between the children of each pair of branches.

Label two branches by their direct matching. Call the other 55 branches rows. A row child is a cell labelled by the arc x→y from its two neighbours in the chosen branches. Each row is a derangement. A repeated arc makes a square. Thus all 56×55 nonloop arcs appear once.

A completion fills the 1,485 row pairs by perfect matchings without triangles or squares. It yields the graph above. We count only neighbours in other rows when considering a cell.

# 03   Selecting 56 same-colour cells

Split the 56 labels equally into two colours. An arc stays if its ends have the same colour and crosses otherwise. At a cell with labels x,y the 54 neighbours exhaust the labels except x,y once in each coordinate by short-cycle exclusion, as in Study 908 §3. Hence both the crossing and staying neighbour counts are even.

Designate 26 entirely staying rows and 24 entirely crossing rows. Leave the remaining five rows unrestricted. Let Z consist of the staying arcs in those five rows.

```
Same-colour heads per tail      27−26=1 remaining
Same-colour tails per head      27−26=1 remaining
```

Thus Z has 56 cells with all tails distinct and all heads distinct. Each permutation has equally many crossings in both directions. Each of the five rows therefore contains an even number of Z cells. The argument is independent of permutation signs.

# 04   Two neighbour inventories

Write I for the 26 designated staying rows and A for the other 29. Choose one of the five unrestricted rows. Let H be its Z cells and S the Z cells in the four companions. Write h=|H| and s=|S|. At each cell u let b and q count its neighbours in H and S respectively.

```
h+s=56       0≤b≤1       0≤q≤4
```

In I, the other 25 staying rows force b+q odd. Each such row receives exactly 56 incidences from Z by perfect matching. Thus b+q=1 everywhere in I.

In A, all 26 staying rows contribute, so b+q is even. Checking the possible values gives

```
b ≤ q        q(q−1) ≤ 3(q−b)
```

For b=0 the values of q are 0,2,4. For b=1 they are 1,3. The second inequality bounds ordered paths between distinct S endpoints through u.

# 05   Assuming 24 in one row

Sum over all cells in the four companion rows. Each H cell contributes once to each of four rows. Each S cell contributes only to the other three. Hence

```
4h = Σb ≤ Σq = 3s      h ≤ 24
```

If h=24 then s=32. Equality gives q=b≤1 at every cell of these four rows. A companion row containing n members of S receives h incidences from H and s−n from S. Thus n=s−h=8 in each companion row.

The number of unordered pairs of S cells in different rows is

```
6×8² = 384
```

Adjacent pairs use internal S edges. Since q≤1 there are at most 16. Every nonadjacent pair needs a common neighbour by diameter two. The endpoints differ in row, tail and head, so this neighbour must be another cell.

# 06   A shortfall of 32 pairs

No cell of I can connect two S cells. In A each Z cell contributes to exactly 28 rows other than its own. Summing the second inequality of §4 gives

```
Σ q(q−1)/2 ≤ 3×28×(s−h)/2 = 336
```

At most 16+336=352 of the required 384 pairs are connected, a contradiction. Since h is even, every one of the five rows satisfies h≤22. This holds for every completed table meeting the binary hypotheses of §3.

Lean counts ordered walks and keeps diagonal returns. Each S cell needs at least h targets outside its row and has 54 backtracks. The upper estimate uses q² in place of q(q−1), keeping the same diagonal on both sides. This permits direct summation of adjacency incidences.

The argument uses diameter two. The shortfall of 32 does not count edges to delete in an arbitrary partial graph.

# 07   When four rows contain Z

Designate one more entirely crossing row. Z now lies in four rows with counts nᵢ. Each cell has at most four neighbours in Z. Within the four rows the maximum is three, hence the actual degree into Z is zero or two by parity.

Let F count cells with four Z neighbours. Let Dᵢ be the sum of Z degrees over the Z cells in row i. This subscripted quantity is local. Then

```
0 ≤ Dᵢ ≤ 2nᵢ
Dᵢ + 2F = nᵢ(28−nᵢ)
```

Use row i for H and the remaining Z cells for S. Each of the nᵢ(56−nᵢ) pairs across the two sets is adjacent or has a unique common neighbour, exclusively. Direct edges give Dᵢ. In A we have bq=b+2·[b+q=4] since q≤3. Summing gives 28nᵢ+2F. Cells of I contribute nothing. Rearrange for the identity.

# 08   Reciprocity between rows

Take different rows i,j. Row i receives 56−nᵢ incidences from Z. Exactly half that many positions have Z degree two. The Z cells of i occupy Dᵢ/2 of these positions.

The nⱼ cells of Z in row j reach distinct positions of row i. Any edge landing in Z there uses a degree-two Z cell in row j as well. At most Dⱼ/2 contacts can land there. Therefore

```
Dᵢ + 2nⱼ ≤ 56−nᵢ + Dⱼ
```

Put f(n)=n(28−n). All rows share the same F. Using §7 gives two tests for every ordered pair.

```
f(nᵢ) ≤ f(nⱼ)+2nᵢ
f(nᵢ)+2nⱼ+nᵢ ≤ f(nⱼ)+56
```

The first follows from Dᵢ≤2nᵢ and Dⱼ≥0. The second uses the fact that a matching edge is counted at both ends.

# 09   Five four-row profiles

List the 249 nondecreasing quadruples of nonnegative even numbers summing to 56. Applying §8 to all twelve ordered pairs leaves only the following profiles. Intersect the individual intervals of §7 for the last column.

```
Staying counts by row          Necessary F
10    10    18    18              80–90
10    14    16    16              84–90
12    12    16    16              84–96
12    14    14    16              84–96
14    14    14    14              84–98
```

Lean ranges the first three half-counts over 0–7, 0–9 and 0–14, recovering the fourth from the sum. Independent code enumerates quadruples directly.

There is no zero. Given 26 staying and 25 crossing rows, all four remaining rows must be mixed. Each contains 10 to 18 staying cells. At least 80 cells simultaneously meet one staying cell from each of these rows. Realization of the profiles is open.

# 10   Returning to five changed rows

Study 907 labels each position by three bits and a coordinate modulo seven. The shift of an arc is the XOR of the two three-bit labels. The original rows have constant shifts, six with zero and seven with each other value.

Keep the labels fixed. Redistribute the arcs of any five rows into permutation rows, leaving all other rows fixed. Count e cells with changed shift. Assume completion. No sign condition is imposed on the new rows.

For each of the seven nonzero linear forms on three bits, 28 rows are predicted to cross. Let m count those among the five. Write t for the total number of prediction errors on this cut and tᵢ for the row contributions.

```
Σ t = 4e           t is a multiple of four
```

Four forms detect any nonzero difference. Each row has even crossing count. Total crossings are unchanged, so the two prediction classes each carry half of t.

# 11   Bounds from a single cut

A cell in any predicted crossing row i expects 27 crossing neighbours. The actual number is even, so it sees an error. Two clients in that row cannot reuse it. Sum over the m selected crossing rows.

```
56+tᵢ ≤ t           t/2 ≤ m(t−56)
```

For m=0 or 5 no arc changes status, impossible. For m=1 only 56 selected arcs cross. Every client in any selected row sees 27 outside crossings and needs another in the other selected rows. Thus its own row could contain no crossing at all, impossible for all five.

For m=2 or 3 divisibility gives t≥76 or t≥68 respectively. For m=4 the unchanged rows include 24 crossing and 26 staying rows. Let c be the sole selected row predicted to stay, with h actual stays. By §6

```
h ≤ 22        s=56−h ≥ 34       t=2s ≥ 68
```

# 12   Pairing the four tests

Assume all five original shifts are nonzero and a cut p has m=4. Write a for the original shift of c. The four others are detected by p and differ from a.

The three cuts missing a have total m equal to eight, two per other row. Removing p leaves two values of two, costing at least 152.

The four cuts detecting a pair under i ↔ i+p over the binary field. Exactly s cells in row c change shift since every new shift belongs to the original five. At a change the new shift is detected by p, so exactly one test in each pair errs there. The row inequality in §11 gives

```
t(i)+t(i+p) ≥ 112+s ≥ 146
```

The sum is divisible by four, hence at least 148 per pair. Include p and the two remaining cuts.

```
4e ≥ 2×148 + 68 + 2×76 = 516
e ≥ 129
```

# 13   Classifying the five shifts

Let k count nonzero original shifts and r count equal unordered pairs among those k occurrences. Over all seven cuts,

```
Σm=4k        Σm(m−1)=2k(k−1)+4r
```

Each nonzero shift is detected four times. Distinct nonzero shifts are detected together twice, equal ones four times. Since 2≤m≤4 we have k=4 or 5.

For k=4 the sum is 16. Two threes and five twos would give 22 in the second equation, below 24. Thus there is one four and six twos. Hence 4e≥68+6×76=524 and e≥131.

For k=5 let w count fours. The sum 20 gives 1+w twos and 6−2w threes. The second equation gives 38+2w=40+4r. Thus w=1 or 3. Section 12 applies in both cases. Every five-row solution satisfies e≥129.

# 14   The cost of a repeated shift

For k=5 with repetition we have r=1 and w=3. Each of the three cuts with m=4 detects both repeated rows and misses a singleton. These singletons differ because §12 shows that the other tests missing the same singleton both have m=2.

The repeated shift is detected four times. The remaining test detects just the repeated rows. They lose at least 76/2=38 of their 112 crossings. Each singleton retains at most 22 original shifts. Thus

```
e ≥ 280−3×22−(112−38) = 140
```

Independent enumeration of all 792 five-shift multisets leaves seven containing zero, 28 with nonzero repetition and 21 with distinct nonzero shifts after testing 2≤m≤4.

Only the last class can give e=129. Then §12 is tight. Row c has 22 stays and 34 changes. Both cuts with m=2 have 76 errors.

# 15   Two exceptional tests at 129

Assume e=129. The four other original shifts fill p=1. Addition of a pairs them. The two tests with m=2 detect these pairs separately since they vanish on a.

Call a nonzero XOR difference between original and new shifts heavy if it equals a, light otherwise. Among the four rows, leaving one's pair gives precisely the light errors. Each pair loses 38 positions. Of 95 errors outside c, 76 are light and 19 heavy.

For each paired set of tests detecting a, subtract the 34 errors in c from the sum 148. The two outside counts sum to 114, are even and at least 56, hence are 56 and 58.

Each outside error is read once by clients in c. Every client reads an odd count at most four. A total of 58 forces one client with three and the rest with one. The two exceptional readings may coincide at one client.

# 16   Three remaining client profiles

At one client of c, let u,v count heavy and light error neighbours and t the number of triple readings. Heavy errors register four times and light ones twice. Thus 4u+2v=4+2t.

At least two readings are single, so u≤1. If u=1 and t=1, then v=1. The light error makes two readings even, impossible. Sum the remaining local possibilities with 19 heavy, 76 light and two triple readings. Columns denote (u,v).

```
(1,0)    (0,2)    (0,3)    (1,2)    (0,4)
  19       35        2        0        0
  18       37        0        1        0
  19       36        0        0        1
```

The second column gives 35 to 37 disjoint two-step paths with light endpoints through clients in c. Matching prevents endpoint reuse. They must coexist with the clients seeing three or four error neighbours.

# 17   A rejected 129-error matrix

Use order 3,4,5,6,7 for original and actual shifts. All margins equal 56 and the off-diagonal sum is 129. For masks 1 to 7 the costs 68,76,76,68,80,72,76 satisfy §11 and the cap of 22.

```
22    5   15    5    9
10   38    0    8    0
 6    6   30    6    8
 8    0    6   32   10
10    7    5    5   29
```

At a client in row 5 let A,B,C,D be actual neighbour shifts from rows 3,4,6,7. All neighbour shifts XOR to zero by §2–3. Unselected rows XOR to 3, so these four XOR to 3. Zeros restrict B and C. The 40 allowed tuples satisfy the indicator inequality

```
[A=3]+[D=7] ≤ [A∈{4,6}]+[C∈{5,7}]+2[C=3]+[D=5]
```

Summing over 56 clients by matching gives 22+29≤10+16+16+5, or 51≤47. This rejects the displayed matrix alone.

# 18   Conclusions and verification scope

The 38 paths forced by equality at 126 in Study 908 cannot coexist with all the requirements of completion. The contradiction concerns the entire equality configuration. Merely finding 38 disjoint paths does not trigger §6.

Fourteen Lean 4.19.0 modules give 119 theorem dependency reports, 62 new. They include the pair double count, the cap 22, the bound 129, the four-row filter and the tuple exclusion in §17. Independent code rechecks 249 quadruples, 792 five-shift multisets and numerical certificates.

The formalization starts from records with matching inventories, row counts and distance conditions. Extraction from arbitrary Moore graphs, the seven projections and parts of the equality interpretation are proved in the text. The accompanying notes give the verification map and replay commands.

Neither universal exclusion of all-even tables nor positive Petersen count follows. One next test is to apply §17 to every candidate row and require agreement across both ends of each matching edge.
