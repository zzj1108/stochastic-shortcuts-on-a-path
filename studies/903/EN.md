# Turns in reverse matching tables

*Study 903   ·   From local changes to global lower bounds*

Zijia Zhang  ·  2027-01-02  ·  Working paper, not peer reviewed

Research, writing and formalization assisted by ChatGPT.

In a hypothetical degree-57 Moore graph of diameter two let P count Petersen copies by vertex set. Let H count positions covered by the most frequent reversing branch chosen separately on each open claw track. Let L count long pentagon positions. We prove

```
H + 2L + 60P ≥ 3,575,572,000
9H + 40L + 2,970P ≥ 52,440,570,000
```

The first threshold improves Study 902 by 48,412,000. At P = 0 and minimum L, the second gives H ≥ 1,953,770,000.

The key is to follow both ends of a reversed path. If a row visits all 56 labels and its three changes lie on triangular turns, each partner lap has at least four changes. When P = 0, across three tables a minimum-score triple forces higher scores on nine distinct triples unless longer turns intervene.

Both bounds still allow P = 0.

# 02   Roots, branches and matchings

The graph has 3,250 vertices, no triangles or squares, and a unique common neighbour for each pair of distinct nonadjacent vertices. The 57 neighbours of a root v are branches. The 56 neighbours of a branch other than v are its children.

Child sets of different branches are disjoint. A child of A is nonadjacent to any other branch B. Their common neighbour is a child of B. Uniqueness in both directions gives a perfect matching of the two child sets.

Choose an unordered triple ABC. Follow matchings from A through B and C back to A. A k-cycle of the resulting permutation on A gives a track of 3k children. Count the two readings only once. There are 168 positions per triple.

```
Q = 3,250 × 29,260 = 95,095,000
T = 3,250 × 1,596 = 5,187,000
```

Q counts rooted triples. T counts rooted unordered branch pairs. Each pair will give one table. Each triple occurs in three tables.

# 03   Scoring open tracks

Period one gives a triangle. At period two opposite children of the hexagon have the same parent. Adding the three branches and v gives Petersen. Conversely each copy supplies a transposition at each of its ten roots. An extra chord would give a triangle.

A track with k ≥ 3 is open. Call its children xᵢ in cyclic order. The mate of xᵢ in the branch of xᵢ₊₄ is xᵢ₊₁, so the tested pair is nonadjacent. The common neighbour of xᵢ and xᵢ₊₄ is a child of an outside branch Dᵢ. The endpoint branches are excluded by matching, and the candidate children xᵢ₋₁ and xᵢ₊₅ in the third branch differ.

```
h = max over D of # { i : Dᵢ = D }
ℓ = # { i : Dᵢ ≠ Dᵢ₊₃ }
H = Σ h                   L = Σ ℓ
```

Split the colours by residue of i modulo three. This gives the three sides, each a cyclic word of length k. Their changes sum to ℓ. The maximum h is taken over the entire track, so it bounds every run on all three sides.

# 04   A unique owner for each arc

Fix v and AB. Use the direct matching to label both child sets by the same 56 symbols. Use the other 55 branches as rows. Row C goes from A via C to B, giving a permutation gᶜ with no fixed point, since a fixed point would give a triangle.

For a ≠ b, child a of A and child b of B are nonadjacent. Their unique meeting lies in a determined outside branch, so the arc from a to b belongs to exactly one row. Define a turn at a by

```
gᶜ(a) = b       τₐ(C) = D       gᴰ(b) = a
```

If two rows map to D then the endpoints of the two arcs coincide by injectivity of gᴰ, so the original rows coincide. Thus τₐ is a permutation of 55 names.

Colour each arc by the owner of its reverse. If xᵢ and xᵢ₊₁ are in A and B, the arc from xᵢ₊₃ via C to xᵢ₊₁ is reversed by Dᵢ. This gives the side of §3 up to reversal.

# 05   Changes and pentagons

At a the outgoing colour of C is τₐ(C), and the incoming colour is its preimage. A fixed point corresponds to a transposition in a row. On an open track an unchanged colour corresponds to a transposition of τₐ. The remaining incidences are corners. Call a corner triangular if its turn has length three.

The pentagon in order consists of v, A, child a of A, child a of B, and B. In star order start at the external label C of v. Visit the C child adjacent to child a of A, child b of B, child b of A, the D child adjacent to child a of B, and finally D.

Thus a lap of the star gives τₐ. Each pentagon has five choices of root, each fixing one pair and one label. Consequently

```
L = 5 × Σ (# labels on cycles of length ≥ 3)
```

This identifies L of §3 with the count in Study 902. Triangular turns are cycles of permutations, unrelated to triangles in the host.

# 06   The cost of longer turns

In a table let h₀ sum h over all open laps in its rows, q₀ count all corners and F count transpositions inside rows. Let B count corners on cycles of τ of length at least four.

At one label let τ have f fixed points, d transpositions, t three-cycles and b positions in longer cycles, and put m = 3t+b. Then

```
f + 2d + 3t + b = 55
15 + 2b ≤ 5m + 15f
```

This is immediate for positive f. Otherwise m is odd and at least three. At three, b is zero. For m at least five use 2b ≤ 2m ≤ 5m−15.

Every transposition inside a row gives two fixed points. Summing over the 56 labels gives

```
840 + 2B ≤ 5q₀ + 30F
```

When F = 0 a table has at least 168 corners. Thus P = 0 implies L ≥ 871,416,000. Equality requires exactly one three-cycle and otherwise only transpositions at every label.

# 07   Reverse runs and three paths

A run is a maximal string of consecutive arcs of one colour along a row cycle. A constant lap has zero changes and is treated separately. Otherwise the number of runs equals the number of changes and is at least two.

A run of colour D in C is retraced exactly backwards by D in colour C. An extension at either end would reverse to an extension of the original run. Thus both length and boundary labels are preserved.

At a triangular turn p the three rows share three such paths, one for each pair. Call the lengths x,y,z. If each incident lap has at least three changes then

```
x + y + z ≤ 55
```

Any two paths meet on the same row cycle. It is simple and has at least one further run, so the paths intersect only at p. After deleting p the three lists are disjoint subsets of the other 55 labels.

# 08   No place for a third corner

Call a row spanning if it has a single 56-cycle. Suppose a spanning C has three changes, all triangular. Read the runs in the following order with distinct colours D,E,F.

```
p → q      q → r      r → p
  D          E          F
```

In row D walk back from q to p. The triangular turns give outgoing colour F at p and incoming colour E at q on D. Since these differ, the incident lap of D cannot have only two runs.

With three runs there would be a third corner s satisfying τₛ(F)=D and τₛ(D)=E. The figure shows the proposed completion. We exclude every location for s on the next page.

# 09   At least four changes

Consider the interiors of the three runs of C. Inside the first, the outgoing colour of D at s is C, contradicting E. Inside the second, both C and D have outgoing colour E, contradicting injectivity of τₛ. Inside the third, F has outgoing colour C, contradicting D.

At the endpoints write τ(a,C) for τₐ(C). The turns give

```
τ(p,D) = F     τ(q,D) = C     τ(r,F) = E
```

Each contradicts one of the required equations. As C covers the whole label set, these possibilities exhaust it. The lap of D therefore has at least four changes. Rotate the argument to cover the other two partners.

D need not be spanning. Even if it splits into many laps, the conclusion applies to the one containing the reverse path. If C itself misses labels, one of those labels could accommodate s and this proof would no longer apply.

# 10   Two changes in a spanning row

Let C go from p to q in colour D and back in colour F, with lengths x,y. If p is triangular then τₚ(D)=F. Let s be the next label after p on D. Reversal gives τₛ(F)=D.

We have s ≠ p. Inside the first path C already maps to D, so F cannot map to D. Inside the second F maps to C. Thus s=q.

The direct arc from p to q cannot also belong to C or F, so both x and y are at least two. The incident laps of D and F consist of this direct arc or its reverse together with the respective reversed path.

```
x + y = 56       3 ≤ x+1, y+1 ≤ 55
```

Both laps have exactly two changes and both miss labels. This is the compensation needed for a spanning row with two changes.

# 11   The first set of weights

For a row write h for the sum of the track maxima over its open laps, q for its number of changes and f for its number of transpositions. Here the single-track quantity of §3 is added across the row. Give each corner a weight w, initially −4.

For spanning rows with three runs adjust the weights by the unordered partition of the actual lengths. The final three entries give the three weights up to order.

```
18  19  19       2   2   2
16  20  20      −1  −1  −1
17  19  20      −1  −1  −1
18  18  20      −4   0   0
14  21  21       0   0   0
```

In the fourth line the weight −4 belongs between the two 18s. Also use four zeros for a spanning four-run row with every run at most 17.

Only the first line has positive weights. At each of its corners the two incident paths have lengths 18 or 19 and sum to at least 37. These weights do not depend on the order of the other two sides of the track.

# 12   Summing around a three-cycle

If a three-cycle contains −4 or has no positive weight, its sum is nonpositive. Otherwise all three rows are adjusted cases from §11, so the path constraint in §7 applies.

With two positive weights, let x be the shared length and y,z the others. Then

```
x+y ≥ 37       x+z ≥ 37       x+y+z ≤ 55
18 ≤ x,y,z ≤ 19
```

Hence x=19 and y=z=18. A corner between two 18s in the third row must carry −4, a contradiction.

With just one positive weight, its neighbours each share length 18 or 19 with it. A zero neighbour is possible in the weight list only between 18 and 20. Together with the remaining path at the positive corner that would give at least 56 steps. Thus both neighbours are negative and cancel the positive weight.

Longer turns contribute at most two per corner, giving the table bound

```
Σ w ≤ 2B
```

# 13   The second set of weights

Give each corner a separate weight u, initially zero.

On a spanning three-run row with three triangular corners put two at each. If any corner is nontriangular, put six on one such corner and zero on the other two. On a spanning two-run row put two at both corners.

For remaining laps put −1 at each corner of a lap with at least four changes. Also put −1 at each corner of a nonspanning lap with two changes. A nonspanning lap with three changes keeps zero.

By §9 a positive triangular corner from the first rule meets two weights of −1. By §10 the same holds for a positive triangular corner on a spanning two-run row. Every three-cycle has nonpositive total. Therefore

```
Σ u ≤ 6B
```

The row totals are six for three spanning runs and four for two spanning runs. At exactly three changes across the row, even a split row has nonnegative total since one change is impossible.

# 14   The cost of splitting a row

A side with j positive changes has lap length at most j times its track maximum. A constant lap has length at most that maximum. Adding over laps gives

```
56−2f ≤ max(1,q) h
```

Suppose f = 0 and the row splits into at least two laps. For q equal to two or three, only one lap changes colour. The constant laps have total length c at least three. Thus h ≥ c + (56−c)/q. Rounding gives the first two entries below.

```
q             2       3       4
minimum h    30      21      17
```

At q=4 either only one lap changes, giving the same formula, or two laps each have two changes, giving h at least 28.

These are necessary lower bounds. Using the same outside branch across sides can increase h but cannot decrease the bounds.

# 15   Two inequalities on every row

Write w and u for the respective row totals. We claim

```
11h + 61q + 29f + w ≥ 398
 3h + 25q +  9f + u ≥ 138
```

Normally use w ≥ −4q and u ≥ −q, with u ≥ 0 at q=3. For q=0 or q at least five use §14. The first inequality is immediate from q=7 and the second from q=6. One change is impossible.

For q equal to two, three or four with positive f use h ≥ (56−2f)/q and round up. At q=3 and f=1, for example, h is at least 18 and both estimates permit equality. For f=0 and a split use the table in §14.

Finally consider spanning rows. Two runs give h ≥ 28 and u=4. Three give h ≥ 19 and u=6, with w ≥ 6 at h=19 and w ≥ −4 at h=20. Four give h ≥ 14 with w=0 whenever h ≤ 17. These cases exhaust the possibilities.

# 16   Two supporting lines for a table

Sum over 55 rows and bound the weights by §§6, 12 and 13. The first line gives

```
21,890 ≤ 11h₀ + 61q₀ + 29F + 2B
22,730 ≤ 11h₀ + 66q₀ + 59F
```

Use six times B instead of twice B for the other line.

```
 7,590 ≤ 3h₀ + 25q₀ +  9F + 6B
10,110 ≤ 3h₀ + 40q₀ + 99F
```

Define the table score J = h₀ + 6q₀ + 6F. The first line gives 11J ≥ 22,730 + 7F, hence J ≥ 2,067. To gain another unit we examine the small remaining margin.

If J ≤ 2,067, assign each row a cost

```
C = 11h + 61q + 36f + w
398 ≤ C             Σ(C−398) ≤ 7
```

The latter estimate follows from Σw ≤ 5q₀−840+30F. Thus every row has C at most 405.

# 17   Isolating length fourteen

Substituting the cases of §15 into C ≤ 405 leaves the following possibilities. Here f counts transpositions inside the row.

```
q     h               f
3     18              1
3     19, 20, 21      0
4     14              0
```

For example a split at q=4 needs h ≥ 17 and hence C ≥ 415. The surviving four-run rows are spanning with all four lengths equal to 14.

In a three-change row a constant lap of length 14 would force 3h ≥ 56−2f+28, impossible. If instead a changing lap contains a run of 14, let x,y be the other lengths and c the total on constant laps.

```
14+x+y+c = 56−2f       max(x,y)+c ≤ h
```

This excludes f=1. At f=0 the sole candidate is h=21, c=0, x=y=21. The zero weights reserved in §11 give C=414, also impossible. No three-change row can have a run of length 14.

# 18   An odd block of four-run rows

Let m be the number of surviving four-run rows. Every run has length 14, hence so does its entire reverse partner. Every turn permutation therefore preserves the m rows and has no fixed point on them.

The whole table has 165+m corners. This number also equals 56×55 minus 2F and minus the even population of turn transpositions, so it is even. Hence m is odd.

Every restricted permutation must have at least three positions on cycles of length at least three. Thus

```
4m ≥ 56 × 3             m ≥ 42
```

Each four-run row contributes 38 to J. Each three-change row contributes at least 37, including the correction for a possible transposition. Therefore

```
J ≥ 55 × 37 + m        m ≤ 32 if J ≤ 2,067
```

This contradiction proves for every table

```
h₀ + 6q₀ + 6F ≥ 2,068
```

# 19   Summing at a root and globally

The maximum on a claw track is the same in all three readings. The tables see the changes on the three different sides. Use a subscript v for a root contribution and let fᵥ count Petersen copies containing v.

```
Σ h₀ = 3Hᵥ       Σ q₀ = Lᵥ       Σ F = 3fᵥ
```

Adding §18 and the second line of §16 separately across the 1,596 tables at a root gives

```
Hᵥ + 2Lᵥ + 6fᵥ ≥ 1,100,176
9Hᵥ + 40Lᵥ + 297fᵥ ≥ 16,135,560
```

Sum over 3,250 roots. Each Petersen copy has ten roots, giving

```
H + 2L + 60P ≥ 3,575,572,000
9H + 40L + 2,970P ≥ 52,440,570,000
```

At any single root, falling strictly below either threshold after omitting the term in fᵥ would force a Petersen copy through that root.

# 20   From one triple to nine others

Assume P=0 through §22. Give a rooted triple its contribution to H plus twice its contribution to L. By Study 902 §6 the lower bound is 37. A triple attaining 37 has a single track of period 56, with h=19 and three changes on each side. Each side has lengths 18,19,19.

The nine runs have distinct colours. Repetition would occupy at least 36 positions while the same outside branch covers at most 19 in all. If the three corners on a side are triangular, §9 gives three receiving triples each having at least four changes on that side.

If all sides satisfy this condition, there are nine different receivers. Each retains an original pair of branches and replaces the third branch by the colour of the reversed run. Different sides retain different original pairs.

# 21   Multiplicity at a receiver

Send three records from each side of a score-37 triple with three triangular corners. One side of a receiver can accept at most three records. Each uses a run of length at least 18, reverse uniqueness prevents a duplicate, and 4×18 exceeds 56.

Let d be the number of receiving sides of a receiver, between one and three. Its total coverage h is at least 18. Write a,b,c for its side changes, at least four on each receiving side, and S for its score.

```
S = h + 2(a+b+c)
S ≥ 39                3(S−37) ≥ 5d
```

A zero on any side gives h at least 56. A minimum of two gives h at least 28 with some other side having at least four changes. A minimum of three gives h at least 19 and a+b+c ≥ 9+d. If all sides have at least four changes then S is at least 42. These cases prove both estimates.

# 22   Counting the receivers

Write r for the number of rooted triples scoring 37 and s for the number scoring at least 39. Let B* count nontriangular corners globally. Let D count receiving sides, retaining their rooted triple, and E be the total score in excess of 37Q.

Each nontriangular corner disqualifies at most one side from sending its three records. Use §21 to cap the number received, then sum the score estimates.

```
9r − 3B* ≤ 3D ≤ 9s
5D ≤ 3E              E ≥ Q − r
```

Thus 3r ≤ 3s+B* and 18E+5B* ≥ 15Q. At minimum L we have B*=0, so

```
r ≤ s              r ≤ 47,547,500
```

This restricts the population of minimum-score triples. Different sources may share a receiver, so nine distinct receivers for each source cannot simply be multiplied by the source count.

# 23   Numerical gain and remaining gap

Return to arbitrary P. By §19 either strict test below implies P ≥ 1.

```
H + 2L < 3,575,572,000
9H + 40L < 52,440,570,000
```

The first threshold increases by 48,412,000 over Study 902. The second is stronger at P=0 and L=871,416,000. Together with Study 902 §26 this gives the interval

```
1,953,770,000 ≤ H ≤ 9,578,314,200
```

The lower endpoint increases by 169,442,000 in this extreme case. Knowing P=0 alone does not justify substituting minimum L into a lower bound for H.

Neither strict test is forced. A remaining question concerns the same pentagon permutation as seen from its five roots. Can concentration of its longer turns in one table be shown to incur extra costs at the other four roots?

# 24   Scope and local examples

Lean 4.19.0 imports only Std. Its 55 theorems cover path reversal, the third-corner obstruction, the two-run case, triangular weights, row splitting, the odd block, global summation and receiver bounds.

Written steps include constructing the arc tables from the graph, decoding runs and corners, aligning the two weight counts by rows and labels, and decomposing the permutations restricted to isolated rows. Table and Isolated expose inputs to the global proof. Formalization from the bare Moore graph axioms remains incomplete.

The independent program enumerates 9,468 arc tables on four, five and six labels up to row reordering. None triggers the key hypotheses of §§9–10. Four further constructed examples, including two on 56 labels, exercise both mechanisms. No embedding of these local examples in the host is claimed.

The program also checks 451,276 permutation cycle types and the two row inequalities. See README.md for replay and Study 902 §§2–7 and 26 for previous results.
