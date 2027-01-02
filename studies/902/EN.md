# Branch reuse and pentagon orbits

*Study 902   ·   Symmetric tables and sliding hexagons*

Zijia Zhang  ·  2027-01-02  ·  Working paper, not peer reviewed

Research, writing and formalization assisted by ChatGPT.

In a hypothetical degree-57 Moore graph of diameter two let P count Petersen copies. On each open claw track choose the most frequent reversing branch, covering H positions in total. Let L count pentagon positions of period at least three, with five choices of origin.

```
H + 2L + 60P ≥ 3,527,160,000
120H + L + 4,320P ≤ 1,150,269,120,000
```

The lower bound uses symmetry among 55 rows at a common branch pair. The upper bound accounts for three consecutive equal colours and the period-three centres retained when sliding a pentagon.

If P = 0 then H is at most 9,578,314,200, a decrease of 184,772,466 from Study 901. If L also takes its minimum, H is at least 1,784,328,000. These bounds still overlap.

# 02   Matching tracks and counting units

Call the 57 neighbours of a root v its branches, each with 56 children other than v. The graph has no triangles or squares. Every two distinct nonadjacent vertices have a unique common neighbour μ. Thus distinct child sets are disjoint and adjacency matches them perfectly.

Choose three branches A, B, C. Follow the matchings in order back to A. A k-cycle gives n = 3k distinct children xᵢ, with parents Rᵢ repeating every three steps. Count the two readings once and take subscripts cyclically.

```
Q = 3,250 × 29,260 = 95,095,000
N₀ = 168Q = 15,975,960,000
```

Q counts rooted unordered triples. Triangles exclude k = 1. If k = 2, opposite children on the hexagon share a parent. Adding the three parents and root gives Petersen. We call the tracks with k ≥ 3 open.

# 03   Removing the closed positions

Count a Petersen copy once by vertex set. Its diameter is two, so an extra chord would give a triangle. At any of its roots the three neighbours and the remaining six children determine a period-two track. Each copy has ten roots, giving the open population

```
N = N₀ − 60P
```

On an open track xᵢ and xᵢ₊₄ are not adjacent. Their mates xᵢ₋₁ and xᵢ₊₅ in the third branch differ, so their common neighbour dᵢ lies in an outside branch Dᵢ.

```
dᵢ = μ(xᵢ,xᵢ₊₄)         Dᵢ = μ(v,dᵢ)
h = max over D of # { i : Dᵢ = D }       H = Σ h
```

Call Dᵢ a colour. Choose any most frequent colour on each track. This extends the coverage count of Study 901 to arbitrary P by summing only over open tracks.

# 04   Pentagon permutations and changes

Each pentagon vertex has 55 outside labels. Match successive groups in star order and take the lap permutation. A fixed point completes Petersen. Each copy has twelve pentagons, each providing one fixed point. Choose one origin and direction per pentagon for the permutation count.

```
pentagons = 3,250 × 57 × 56² / 10 = 58,094,400
L = 5 × Σ (# labels on cycles of length ≥ 3)
```

Choosing neighbours on both sides of an edge fixes the fifth vertex, giving 56² pentagons per edge. With no fixed point, oddness forces at least three labels on long cycles. Each fixed point can offset at most three labels in this estimate.

```
L + 180P ≥ 871,416,000
```

Let ℓ count changes of colour at stride three on a track. Section 17 proves Σ ℓ = L by positions.

# 05   A supporting line on one track

Split Dᵢ by residue modulo three into three cyclic words of length k, the sides. Their changes sum to ℓ. A constant side gives h ≥ k. Otherwise each maximal run has length at most h and their number equals the change count.

```
ℓ < 3(j+1)    ⇒    k ≤ jh       (j ≥ 1)
```

At least one side changes at most j times. Taking j from one to six with k ≤ 56 and integer rounding gives

```
51k ≤ 84h + 140ℓ
```

For example if 9 ≤ ℓ ≤ 11 and k ≤ 54 then 84h ≥ 28k and 140ℓ ≥ 1,260. At 55 or 56 we have h ≥ 19. The other intervals work the same way, and ℓ ≥ 21 suffices directly.

```
17N ≤ 84H + 140L
```

This line can be used independently. We next link triples through a common branch pair.

# 06   The two lowest scores of a triple

First take a triple with no period two. Its score c sums h + 2ℓ over tracks. For k ≤ 53 the intervals of §5 give 53(h + 2ℓ) ≥ 36k. If 56 splits into two or more tracks each has k ≤ 53, so c is at least 39.

For a single track k = 56. Grouping by the side with fewest changes gives

```
ℓ          0–5    6–8    9–11    12–14   15–17
min h       56     28      19       14      12
```

At 18 or 19 changes h ≥ 10, and from 20 on the cost exceeds 38. Thus c ≥ 37. All possibilities with c ≤ 38 are below. The last column gives the number of runs on each side.

```
c     h     ℓ     runs
37    19     9       3
38    20     9       3
38    14    12       4
```

For example at h = 20 each side needs at least three runs, exhausting all nine.

# 07   Fifty-five rows at one branch pair

Fix a root v and an unordered pair AB. Identify labels by the direct matching. Each other branch C gives a permutation gᶜ from A through C to B and back directly to A. Each arc between different labels belongs to exactly one permutation by uniqueness of the meeting.

In row C and column D enter the number of arcs of gᶜ whose reversals belong to gᴰ. Reversing the arc proves symmetry. Each row sums to 56. Without period two the diagonal vanishes.

```
W(C,D) = W(D,C)          Σ over D of W(C,D) = 56
```

If xᵢ is in A and xᵢ₊₁ in B, the arc from xᵢ₊₃ through C to xᵢ₊₁ and back to xᵢ is reversed via dᵢ from xᵢ to xᵢ₊₄. Thus a row gives the colour frequencies on the AB side across the tracks.

# 08   Five extra units by parity

Suppose the table has no period two. View positive entries as edges of a simple graph. A row scoring 37 has entries 18, 19, 19. At 38 there are either three entries from 16 to 20 or four 14s. Two runs cannot share a colour since their combined length exceeds h.

Four 14s force four neighbours above 37. Otherwise if at most one row scores at least 39, all entries on edges are between 16 and 20. Row sum 56 forces degree three everywhere, impossible on 55 vertices by parity.

A total excess at most four now leaves two rows at 39 and the other 53 at 37. Removing the shared entry v′, the two rows have identical counts of 18s and 19s to the other 53. The equation below has at most one nonnegative solution.

```
18a + 19b = 56 − v′       0 ≤ a,b ≤ 3
```

Their degrees agree, again giving odd degree sum. Each table therefore costs at least 55 × 37 + 5 = 2,040.

# 09   A lower bound retaining the copy count

If a row has f ≥ 1 two-cycles, score only its open tracks. All remaining periods are at most 54, so §5 gives 3(h+2ℓ) ≥ 2k. The row satisfies

```
3c ≥ 2(56−2f) = 112−4f
```

Let F be the table total of two-cycles. For F positive, summation gives 3Σ c ≥ 111 × 55 + 1 − 4F. Together with §8 this gives, for every table,

```
Σ c + 6F ≥ 2,040
```

There are 3,250 × 1,596 tables. Each rooted triple enters three tables. A Petersen copy enters three tables at each of ten roots. Sum and divide by three.

```
H + 2L + 60P ≥ 3,527,160,000
```

At P = 0 and L = 871,416,000 this forces H ≥ 1,784,328,000. Section 5 alone gives 1,780,870,000.

# 10   Hexagon states and switching ends

We turn to the upper bound. Five consecutive children, the root and three branches form a state Qᵢ. Its core is the hexagon below. The remaining tips are common neighbours of opposite pairs. Each core vertex and its three neighbours in the state specify a claw.

```
v     Rᵢ     xᵢ₊₃     xᵢ₊₂     xᵢ₊₁     Rᵢ₊₁
```

Deleting a claw leaves a five-child path uniquely extended by matching. Mark a centre if its period is three. Write tᵢ for the mark at Rᵢ in Qᵢ, unchanged in Qᵢ₋₁. At base vRᵢ take rows B, C from the other two branches and columns xᵢ and xᵢ₊₃.

```
σ⁻¹(B) = Dᵢ       σ(B) = C       σ(C) = Dᵢ₋₁
```

As in Study 901 §5 the column matching gives the row permutation σ. The far end cannot have period two, and tᵢ equals one exactly when Dᵢ₋₁ = Dᵢ. Moving around the core, all claws remain open.

# 11   A period-three test at a child

Let sⱼ mark the core child xⱼ. It occurs in three windows with neighbours xⱼ₋₁, xⱼ₊₁ and Rⱼ. Using these as ordered branches, extend the known path at both ends to obtain

```
xⱼ₋₂   Rⱼ₊₁   v   Rⱼ₋₁   xⱼ₊₂
xⱼ₊₃   dⱼ₋₁   dⱼ₋₃   xⱼ₋₃
```

The last child already meets the first. Only the link between the two d vertices is unsettled. By matching uniqueness and openness this edge is present exactly when sⱼ = 1.

When the root is marked the child track has length nine. If both sⱼ and sⱼ₊₂ are one, dⱼ₋₃ and dⱼ₊₁ both meet dⱼ₋₁ and xⱼ₊₁. The latter two lie in outside and original branches respectively. Thus the two middles coincide.

This gives adjacent xⱼ₋₃ and xⱼ₊₅ a common neighbour, a triangle. Therefore on a nine-point track

```
sⱼ + sⱼ₊₂ ≤ 1
```

# 12   Two double counts

On each track let m count adjacent agreements and q count starts of three equal consecutive colours, including wraparound. On period-three tracks only, put M = 9 and b = Σ sⱼ. Elsewhere set M = b = 0.

```
m = Σ tᵢ             q = Σ tᵢ tᵢ₊₁
Σ m = Σ M            Σ q = Σ b
```

For the first identity each tᵢ occupies two windows. Every marked core vertex occurs as a neighbour twice. Restricting the m sum to period three instead counts occurrences of core edges marked at both ends.

For the second identity consider marked pairs at core distance two. Read each once at the intervening centre in q. Reading at both endpoints instead, a marked root sees sᵢ₊₁ or sᵢ₊₃ at distance two. Each sⱼ occurs twice this way, cancelling the factor of two.

Section 11 gives b ≤ 4. Let E count windows on this track where the root is marked but no centre at distance two or three is marked. Then

```
2b + E ≤ 9           (k = 3)
```

# 13   Marks left by special tracks

Set S = 12 on a constant period-four track and zero elsewhere. Each position of such a special track switches to period three. Let a count received special positions on a track, so Σ a = Σ S.

One contact fills an arm. The four children in the special colour D match the four residue classes modulo four, three children each. Any three of the four branches still give a special track by Study 901 §6. Thus all three transitions of the row permutation give special contacts.

Number the filled arm 0, 3, 6. In each of its two windows a special neighbour has a mark on its other side. This forces s₀, s₃, s₆ all to be one. Section 11 excludes all six others. Thus E = 0 and no second arm can fill.

```
a > 0     ⇒     a = b = 3       E = 0
```

Only the open tracks and the special matching chart enter here, so the argument allows positive P.

# 14   The period-three inequality

Equal tests at spacing four have middles sharing a parent and a child, hence coinciding. On nine positions this would give adjacent children a common neighbour. The chosen colour is independent on the stride-four nine-cycle, so h ≤ 4.

If h = 4, the four vacancy gaps in stride order are 2, 1, 1, 1. The hits are consecutive in the original order. Three agreements hit all three arms and switch to period three, so a = 0, m ≥ 3 and q ≥ 2.

Assign this track the fee F = 2m + 6E. Section 16 explains the coefficients. The preceding conditions and §§12–13 give

```
240h + 48M + 18b + 30a + F
                    ≤ 144n + 48m + 18q
```

One tight choice is h = 4, m = 3, q = 2, b = 4, E = 1, giving 1,476 on each side. This checks the local arithmetic only.

# 15   Two slides at a long position

A core edge together with its state specifies a pentagon. Use the three-edge arc centred there and the tip common to its ends. The other four vertices are consecutive pentagon labels. Call the edge position long if the pentagon period is at least three.

Write the core in order a,b,c,d,e,f and choose edge ab. The pentagon uses f,a,b,c and the tip μ(f,c). Sliding the label window in either direction retains that pentagon.

```
slide at a     remove μ(b,e)     keep a,c,d,f
slide at b     remove μ(a,d)     keep b,c,e,f
```

The four retained core vertices keep their three state neighbours and hence their marks. Both slides are reversible. For each pentagon the long positions form cycles of length five times the period, with two directions per position.

# 16   Paying for long positions

Call a state empty if it has no marks. At each long position count directions leading to empty states, adding two if the current state is nonempty. The sum is 2L since each long position in an empty state receives two directions.

In a nonempty state, if both a and b are marked, each slide keeps a mark. The fee of two is paid by 2m from §12 on marked tracks. If an unmarked endpoint has a marked neighbour, charge it four, which suffices.

Otherwise a,b,c,f are unmarked. Only d or e can be marked. At least one slide keeps a mark and the fee is at most three. Charge one such mark three. It sees no mark at distance two or three and can be charged by only two edges, so 6E suffices.

An empty state only needs a unit per direction that can still reach an empty state. Section 17 specifies the test.

# 17   Returning to the colour word

The long tests for vRᵢ₊₁ and vRᵢ in Qᵢ are respectively as follows. Starting at the third branch label on the pentagon, one lap in the two directions gives the same branch exactly for a transposition. Openness excludes a fixed point. See Study 883 §§5–6.

```
[Dᵢ ≠ Dᵢ₋₃]             [Dᵢ ≠ Dᵢ₊₃]
```

Each change contributes two ends and each long position has two ends, so Σ ℓ = L. For period at least four, include each long endpoint in F by the following rule.

Charge four if tᵢ or tᵢ₊₁ is one. Otherwise the right test slides to Qᵢ₊₁. Charge one if tᵢ₊₂ is zero, zero if it is one. For the left test slide backwards and use tᵢ₋₁. A new marked neighbour rules out an empty target.

```
2L ≤ Σ F
```

Overpayment in nonempty states is allowed. Keep the fee of §14 for period three.

# 18   From colours to a binary word

Use one for the preferred colour and zero otherwise. Let g count adjacent zero pairs, e those pairs also equal in actual colour, and q₁ starts of three ones. Counting ones at the ends of adjacent pairs gives

```
n + m = 2h + g + e
```

For a comparison of Dᵢ and Dᵢ₊₃ read six bits x,y,z,t,u,v starting at i−1. Temporarily make all zeros distinct colours. Let C count both endpoint fees.

```
R(x,y,z,t) = 4     if y=1 and (x=1 or z=1)
R(x,y,z,t) = 1−zt  otherwise
C = 0              if y=u=1
C = R(x,y,z,t) + R(v,u,t,z)   otherwise
```

Restoring the colours, each equal zero pair affects at most two windows, with two endpoint tests per window and increase at most four per test. A disappearing long test can only reduce the fee. Hence

```
F ≤ Σ C + 16e
```

# 19   Sixty-four local comparisons

Index by five bits, most significant bit first. The integers below give a potential φ. Each row starts with its first index on the left.

```
 0     32  32  32  35  27  27  30  30
 8     27  27  27  30  20  20  24  24
16     20  20  15  15  15  15  10  10
24      5   5   0   0   8   8   4   4
```

Compute the remainder ρ for each six-bit word. The product xyz indicates three initial ones.

```
ρ = 20 + 18xyz − 30x − C
               + φ(yztuv) − φ(xyztu) ≥ 0
```

There are 64 inputs. Lean checks each. Starting from zero, the independent calculation repeatedly updates maximum path weights with edge weights C − 20 + 30x − 18xyz, recovering the table. Potentials cancel around the track.

```
Σ C + Σ ρ + 30h = 20n + 18q₁
```

# 20   Runs of seven and eight

For k ≥ 5 the positions i, i+4, i+8 cannot all agree. Otherwise merging the middles twice makes an outside child meet xᵢ and xᵢ₊₁₂. These distinct children already have a common parent. Summation gives 3h ≤ 2n.

Let u and w count maximal constant runs of lengths eight and seven on these tracks. The next four slots after a run of length j all miss its colour. Stride four gives this for eight. For seven use maximality first, then the stride for the last three. The same holds backwards.

Index a run from zero. Reserve three zero pairs immediately after a preferred run or three inside any other run. Translating every reserved start back by three puts it in its own run, proving disjointness.

```
preferred    j, j+1, j+2    →    j−3, j−2, j−1
other        3, 4, 5        →    0, 1, 2
g ≥ 3(u+w)
```

# 21   Additional slack from eight hits

Write u = u₁ + u₀, separating preferred and other eight-runs. Each preferred eight-run has at least four zeros on either side. Evaluate the remainder of §19 at starts −4 through 4.

```
start    −4  −3  −2  −1   0   1   2   3   4
ρ        18  10  10   0   8   8   8   8   8
sum      78
```

Starts of successive preferred eight-runs are at least twelve apart, so these nine starts are disjoint across runs. Each other eight-run contains six monochromatic triples in the original word that q₁ misses.

```
Σ ρ ≥ 78u₁            q − q₁ ≥ 6u₀
```

Dark cells show preferred hits. The line marks the nine starts used in the table.

# 22   Balance on ordinary tracks

On a long track or a period-four track with h ≤ 8 write d = 2n − 3h. Both classes give d ≥ 0. Set u and w to zero at period four. Define the balance after coverage and fees by

```
Z = 144n + 48m + 18q − 240h − F
```

By §§18–19 we have

```
144n + 48m − 240h = 48(d+g+e)
F ≤ 10d + 18q₁ − Σ ρ + 16e
Z ≥ 38d + 48g + 32e + 18(q−q₁) + Σ ρ
```

Use §§20–21 and retain only terms involving the two run lengths.

```
Z ≥ 144(u+w) + 108u₀ + 78u₁
Z ≥ 222u + 144w
```

Thus a high frequency on one track can be paid for by the gaps and slack it forces on another. We next bound the amount needed.

# 23   The three exceptional profiles

Arrange the twelve tests by residue modulo four. Two equal colours in a column merge their middles, forcing the third test as well. Thus the preferred colour occurs zero, one or three times per column. Only the following profiles exceed eight.

```
h    columns    min m   min q   max F   min Z
 9    3330        6       3      48     −138
10    3331        8       6      32     −212
12    3333       12      12       0     −360
```

At nine the hit runs have lengths 3, 3, 3, and at ten they have lengths 7, 3. Each miss affects at most two stride-three tests, so ℓ ≤ 2(n−h). Each test charges at most four at each end.

```
F ≤ 8ℓ ≤ 16(n−h)
```

The term 30S covers the cost of 360 exactly on special tracks. Write r and t for the numbers of tracks with nine and ten hits, respectively.

# 24   From source tracks to maximal runs

We use the transfer of Study 901 §§10–12. It needs only the matchings, girth and explicit child counts. Name the first three column middles 12, 13, 14 and the original children 0 through 11. At ten hits, 15 meets 3 and 7 while 16 meets 11. Two other triples contain the paths

```
11   0  12   8   9  13   5   6  14   2   3  15
11  10  14   2   1  13   5   4  12   8   7  15
```

Each path gives eight equal tests and its endpoints are nonadjacent, forcing a long track. The middles recover four children of the omitted branch. The source must omit one of the two endpoint parents, giving at most two sources.

At nine, children 3, 7, 11 meet 15, 16, 17 separately. The seven interior tests agree, and the mate of 11 excludes both extensions. Only one group among the interior eleven has three children, recovering a unique source.

```
15  3  4  12  0  1  13  9  10  14  6  7  16
Σ u ≥ t             Σ w ≥ r
```

# 25   Cancellation across the graph

Use the expression Z from §22 for all tracks. We keep the period-three correction in the following form.

```
Z ≥ 48M + 18b + 30a         (k = 3)
```

Add the contributions of period three, special tracks, the two high-frequency exceptions and ordinary tracks. Sums below run over all open tracks.

```
Σ Z ≥ 48Σ M + 18Σ b + 30Σ a − 30Σ S
            + 222Σ u + 144Σ w − 212t − 138r
```

Cancel the special contacts and use both identities of §12. The definition of Z cancels 48Σ m and 18Σ q. With §24 and Σ F ≥ 2L this gives

```
144N ≥ 240H + Σ F + 10t + 6r
120H + L + 5t + 3r ≤ 72N
```

Thus the counts of nine-hit and ten-hit tracks alone give further deductions from the main bound.

# 26   Numerical and distributional bounds

Restore N = N₀ − 60P. Combining §§4 and 25 gives two estimates valid for all P.

```
120H + L + 4,320P ≤ 1,150,269,120,000
120H + 4,140P ≤ 1,149,397,704,000
```

Now set P = 0. Even with an independent choice on each track, at least 6,397,645,800 positions across the graph escape the preferred branches.

```
H ≤ 9,578,314,200         H/Q ≤ 100.72364
9,763,086,666 − 9,578,314,200 = 184,772,466
```

A triple has 168 positions and 54 possible colours. Even a single choice covers at least four positions. If b₀ counts triples covering at most a hundred after independent choices, then

```
4b₀ + 101(Q−b₀) ≤ H        b₀ ≥ 270,937
```

The mean concerns all rooted triples. Individual triples may still lie well above it.

# 27   Numerical tests for a Petersen copy

Sections 5 and 9 give two strict tests. Either one implies P ≥ 1.

```
H + 2L < 3,527,160,000
21H + 35L < 67,897,830,000
```

Neither test has been forced. Under P = 0 and exactly one three-cycle with twenty-six transpositions on every pentagon, L equals 871,416,000. Even then the permitted interval remains wide.

```
1,784,328,000 ≤ H ≤ 9,578,314,200
```

When L rises, the first lower bound drops by two per unit while the upper bound falls by only one per 120 units. Increasing the floor for L alone cannot close these two bounds.

A more specific question asks if the low-score rows of one table can retain their run lengths and compatible neighbours in the two other tables of the same triple. Section 9 uses threefold counting alone.

# 28   Formal scope and replay

P902.lean uses Lean 4.19.0 with Std only. Its 79 theorems include reused graph lemmas. Checks cover the three sides, parity arithmetic, the child chord obstruction, slide fees, binary potential, track summation and numerical implications with P retained.

The inputs are explicit in Ledger, Evidence, Ordinary and Joint.Account. Building them from the graph, identifying the slide and switching correspondences, bounding source multiplicity and transferring the reverse arc tables remain written steps. Formalization from the bare Moore graph axioms is incomplete.

The independent check.py reconstructs slides and their inverses, checks 4,096 core mark and long-edge patterns, derives the potential and examines 75,547 period partitions including closed cycles.

Series references are Study 872 §§2–4 and 10, Study 883 §§3–6 and 14, and Study 901 §§4–13. See README.md for logs and reproduction.
