# Pentagon parity across five roots

*Study 904   ·   Forced splitting and runs of length thirteen*

Zijia Zhang  ·  2027-01-02  ·  Working paper, not peer reviewed

Research, writing and formalization assisted by ChatGPT.

Let P count Petersen copies in a hypothetical degree-57 Moore graph of diameter two. Use the coverage H and long pentagon count L of Studies 902 and 903. Let S count rooted triples consisting of a single lap of period 56. We prove

```
36H + 63L + 144S + 2,700P ≥ 129,405,276,000
12H + 1,325L + 392,100P ≥ 1,179,461,556,000
```

If P=0 and L=871,416,000 then S=0. All triple permutations split, and scores 37 and 38 are impossible. Moreover

```
H ≥ 2,069,613,000
```

This improves the lower bound under the same conditions in Study 903 by 115,843,000. The estimates still allow zero Petersen copies.

# 02   Tracks and counting units

A root has 57 neighbours called branches. The neighbours of a branch other than the root are its children. There are no triangles or squares, and any two distinct nonadjacent vertices have exactly one common neighbour. Thus child sets are disjoint and adjacency matches any two perfectly.

Fix the root and an unordered triple ABC. A lap along the three matchings permutes the 56 children of A. A k-cycle gives a track of 3k children. Changing the origin or direction preserves the period partition.

```
Q = 3,250 × 29,260 = 95,095,000
T = 3,250 × 1,596 = 5,187,000
```

Q counts rooted triples and T rooted unordered pairs. Each triple appears in three tables and each table has 55 rows. Period one would give a triangle. A transposition together with the root and the three parents gives Petersen, and each copy gives one transposition at each of ten roots. Count copies by vertex set.

# 03   One table and one pentagon

Fix v and a branch pair AB. Identify their two sets of 56 labels by direct matching. Each remaining branch C gives a row permutation gᶜ from A through C to B. An arc from a to b goes from child a of A via a child of C to child b of B.

Every directed nonloop arc has one owner, since endpoints with different labels are nonadjacent and have a unique meeting. The turn at a is defined by

```
gᶜ(a)=b      gᴰ(b)=a      τₐ(C)=D
```

The pentagon in order is v, A, child a of A, child a of B, B. Each vertex has 55 outside neighbours. Following the exterior matchings in star order for a lap takes C to D and gives τₐ, as in Study 903 §5.

Changing roots cyclically shifts the product of the five matchings, hence conjugates it. Reversal takes its inverse. The five readings have the same cycle type and sign. In the diagram a₁ and a₂ denote the children. Orange lines indicate matching order only.

# 04   Five roots share one sign

There are 58,094,400 pentagons, each read at five roots, giving exactly 56T table labels. Let Z count pentagons whose turn on 55 labels is odd, once per pentagon.

Write f for fixed points, d for transpositions, r for positions in longer cycles and z for the sign bit, one for odd. If f=0 then r is odd and at least three. At r=3 the permutation has one three-cycle and 26 transpositions, hence z=0. Thus

```
3 ≤ r+3f            3+2z ≤ r+5f
```

Each fixed point is an endpoint of a transposition inside a row. Their total is 2×3×10P. The total number of positions on longer cycles is L.

```
L₀ = 871,416,000
L₀ ≤ L+180P         L₀+10Z ≤ L+300P
```

The factor ten comes from charging the same odd bit at all five roots.

# 05   Recovering triple signs

Add signs modulo two. Order the children in each branch and write b(AB) for the sign bit of the matching. The sign of a triple is the sum on its three pairs. Write d(A) for the sum over the 56 pairs incident to A.

On the 3,080 row-label pairs of table AB, first advance along the row and then apply the turn at the arrival label. This reverses each arc and consists of 1,540 swaps, an even permutation.

The sum of row signs therefore equals the sum of turn signs. Denote the latter by c(AB). Summing over third branches gives

```
c(AB) = b(AB) + d(A) + d(B)      mod 2
```

Each d appears twice around a triple, so

```
sign(ABC) = c(AB) + c(BC) + c(CA)      mod 2
```

This proves the recovery relation of Study 359 directly in the notation of 55-point turns.

# 06   Odd pentagons and single laps

At each root mark the pairs with c=1 among its 57 branches. Every marked degree is even. Indeed summing §5 at A gives d(A) from the matching terms, 56 copies of d(A) which cancel, and another d(A) from all remaining degree terms since their total over all branches is even.

Let b count marked pairs globally, so b ≤ 5Z. Let tⱼ count rooted triples with j marked pairs and O count odd triples. A vertex of positive even degree contributes at least half its degree in pairs of incident edges. Hence

```
55b = t₁ + 2t₂ + 3t₃
b ≤ t₂ + 3t₃          O = t₁+t₃
3O ≤ 163b ≤ 815Z
```

Equivalently, 3(j mod 2)+j(j−1) ≤ 3j for j from zero to three. The second term counts ordered pairs of incident marked edges and sums to at least 2b.

A 56-cycle is odd, so S ≤ O. At P=0 and L=L₀ we get Z=0, hence every triple splits. By Study 902 §6 each original triple score Σ(h+2ℓ) is at least 39, with notation as in §7.

# 07   Adjacent agreements across roots

On an open track of period k ≥ 3, denote the children by xᵢ and their parents by Rᵢ cyclically. By Study 903 §§3–4 the common neighbour of xᵢ and xᵢ₊₄ belongs to an outside branch Dᵢ, the owner of the reverse arc in the relevant table.

Write h for the maximum frequency of one name in Dᵢ, ℓ for the number of changes at stride three and m for the number of adjacent agreements. Split the positions by residue modulo three into three sides of length k. Put M=9 when k=3 and zero otherwise.

```
H = Σ h          L = Σ ℓ          Σ m = Σ M
```

The second identity counts table corners. For the third use Study 902 §§10–12. Marking xᵢ specifies the directed base vRᵢ and unordered grid edge xᵢ₊₁xᵢ₊₂. The rows of its ends recover the other two branches B,C and matching uniqueness recovers the marked track.

At Rᵢ the matching from column xᵢ to column xᵢ₊₃ sends the rows Dᵢ,B,C to B,C,Dᵢ₋₁ respectively. The two D names coincide exactly at new period three. Switching ends is reversible, giving global cancellation which need not hold at one root.

# 08   How much can one colour pay?

First suppose none of the three sides is constant. Split each cyclic side into maximal monochromatic runs. There are ℓ runs altogether. Suppose a colour has r runs, a occurrences and m′ adjacent agreements.

With one run it occurs on just one side and m′ is zero. With two runs it can contribute only if the runs are on different sides. Adjacent positions between these two sides form a matching, so 2m′ ≤ a. For at least three runs use m′ ≤ a. Since a ≤ h we obtain

```
2m′ + a ≤ rh          2m′ ≤ (r−1)h
```

Let d count the colours. Sum over the track to obtain

```
2m + 3k ≤ ℓh          2m ≤ (ℓ−d)h
3k ≤ dh
```

Also every side has at least two changes. If ℓ is less than 3(j+1), some side has at most j runs and k ≤ jh.

# 09   Just one repeated colour

If m is positive then d ≤ ℓ−1, so 3k+h ≤ ℓh. Assume also

```
ℓh < 3k + 2h
```

Section 8 forces d=ℓ−1. One colour has two runs, on different sides. If ℓ ≤ 10 and every side has at least three runs, one of the two relevant sides has exactly three. Its repeated run has length at least k−2h, leaving at most 3h−k for the other. We must also allow a side with only two runs.

If k ≤ 2h, the bound 2m ≤ h already gives m+k ≤ 3h and 2k ≤ 5h. Otherwise every side does have at least three runs. At ℓ=9 both repeated runs then have length at least k−2h. Consequently

```
2m ≤ h
ℓ ≤ 10   ⇒   m+k ≤ 3h
ℓ = 9    ⇒   2k ≤ 5h
```

These extra restrictions remove several integer candidates close to the minimum cost.

# 10   Constant sides and track cost

If a side is constant then h ≥ k. At most h−k occurrences of its colour lie elsewhere, each contributing at most two adjacent agreements. The remaining two sides have just k adjacent pairs between them.

When ℓ ≤ 3 at least two sides are constant. If their colours differ, the third side contributes at most 2(h−k). If equal, h ≥ 2k and the total is at most k+2(h−2k). Therefore

```
m ≤ k+2(h−k)
ℓ ≤ 3    ⇒    m ≤ 2(h−k)
```

Define the cost on any open track by

```
C = 9h + 15ℓ + M − m
```

With a constant side, k ≤ 56 gives C ≥ 9k+M. For k ≤ 7 and positive ℓ we get at least nine more. Having a constant side does not require both other sides to be constant.

# 11   Numerical bounds on one track

Sections 8–10 give the simultaneous bounds below.

```
k             C ≥
3–56          5k+16
3–28          7k
8–53          5k+32
29–48         5k+39
3–7           9k+M
49–56         288
52–56         297
56            306
```

With no constant side, if ℓ ≥ 18 and h ≤ 30 use 2m ≤ ℓh−3k and (ℓ−18)h ≤ 30(ℓ−18) to get 2C ≥ 540+3k. For larger h use m ≤ 3k directly.

It remains to check ℓ from 6 to 17. Fix ℓ and put j equal to the integer part of ℓ/3. Apply k ≤ jh, the linear conditions in §§8–9 and m ≤ 3k. Lean proves each case by integer arithmetic. The next page gives a reproducible finer check.

# 12   Rechecking the low-cost range

For each k and ℓ in the nonconstant case it suffices to test h from the ceiling of k/j to 3k. Set R = ℓh−3k. Start with the smaller of 3k and the integer part of R/2 as a cap on m.

Use zero when R is less than h. For h ≤ R < 2h also enforce the three bounds of §9. At ℓ=9 with 2k greater than 5h only m=0 is allowed. Substitution of the final cap gives a necessary lower bound for cost.

```
k     C <     (h, ℓ, m)
51    297     (17, 9, 0)
52    306     (18, 9, 0)  (13, 12, 0)
53    306     (18, 9, 0)
```

Also, if k ≤ 7 and C < 9k+M+9, then ℓ=0. With no constant side we have ℓ at least six, which suffices directly. The table gives necessary conditions only.

# 13   Correcting the score of a triple

In one rooted triple let f count transpositions and let s be one exactly for a single period-56 track. Define

```
e = Σ C + 36f + 27s − 333
```

Sum over open tracks only. We prove e is nonnegative. If s=1 use C ≥ 306. If f is positive and at least two tracks are open, §11 gives

```
Σ C + 36f ≥ 5(56−2f)+32+36f ≥ 338
```

With just one open track and f=1 we have k=54, giving C at least 297. For f at least two with a remaining open track, 5(56−2f)+16+36f already suffices. With no open track f=28.

It remains to study partitions with no transpositions and at least two open tracks. They determine whether a whole table can approach minimum cost.

# 14   Low costs in split partitions

Set f=s=0. If all periods are at most 28 the cost is at least 7×56. If the largest lies between 29 and 48 it contributes 5k+39. The remaining periods sum to at least eight, adding at least 32 in constant terms. The total is at least 351.

If the largest is at least 49 and there are two more tracks, the cost is at least 288+36+36. With just one other period equal to seven it is at least 288+63. Thus below 351 there are exactly two tracks with smaller period between three and six.

```
small    large    lower sum
  3        53       36+297 = 333
  4        52       36+297 = 333
  5        51       45+288 = 333
  6        50       54+288 = 342
```

This proves e ≥ 0. If e < 9 the small track has no changes and the large track must satisfy the table in §12.

# 15   Two run profiles in all three tables

Continue with f=s=0 and e < 9. The possibilities for the large track are listed below. The final column applies simultaneously to all three tables of the triple.

```
k     h    ℓ    runs per side
51    17    9      3
52    18    9      3
52    13   12      4
53    18    9      3
```

In the three-run cases each side needs at least three runs to fit k positions. Together the sides have exactly nine. Each run therefore has length at least k−2h, hence at least 16, and at most 18. In the four-run case all sides must have four runs of length exactly 13.

From now on only nonconstant laps contribute runs. Call a row regular if its runs fit either of these profiles.

```
A     3 runs       16 to 18 each
B     4 runs       13 each, one 52-lap
```

A B row has one active lap on 52 labels. The other four labels are outside that lap.

# 16   The only possible exception

In a given table let F count transpositions inside rows and q count corners. Define

```
W = Σ (e+9s)
```

If F=0 and W < 18 then at most one row has e+9s ≥ 9. Section 15 classifies every other row. Call the possible exception X.

By Study 903 §7 reversing a maximal run gives a maximal run of equal length in another row. Self-pairing is excluded by F=0. Therefore every run of X has length 13 or a length from 16 to 18.

If X splits, §14 bounds its smaller period by six, so that lap cannot contain a run. Its large lap cannot be constant on this side since §10 would give cost at least 9×50. If X does not split, its only lap likewise cannot be constant. Thus all its runs occupy a single lap with length k among

```
50, 51, 52, 53, 56
```

# 17   Recovering the exceptional row

Let X have d runs of length 13 and n others with lengths from 16 to 18. Each other row has zero or four runs of length 13. Equal lengths occur in reverse pairs across the table, so d is even.

```
13d + 16n ≤ k ≤ 13d + 18n
```

At d=2, at most one other run gives k at most 44, while two or more give at least 58. At d=4 no further run fits, forcing k=52. At d=0 we need n=3. Larger even values are impossible.

Thus every row is regular when W < 18 and F=0. We did not require X to be regular on all three sides. We used only the reverse partners available within this table.

# 18   Restrict only to active labels

Let b count B rows. Each A row has three changes and each B row four, so q=165+b. Since F=0 the turns have no fixed points. The total of 56×55 positions is even and deleting the turn transpositions leaves q even. Therefore b is odd.

Fix a label. Take just the B rows whose 52-lap contains this label and call them active. Their outgoing arcs belong to runs of length 13. Each reverse run also lies on the 52-lap of a B row and contains the same label. Thus the turn maps the active set to itself. Injectivity makes it a permutation.

Only the currently active rows have this property. Each B row has four other labels which could be paired with constant laps of other types. Treating all B rows as a common invariant set would not be justified.

# 19   Eleven rows and 176 corners

At a label let a count inactive B rows, t count transpositions among the active rows and u count their positions in longer turn cycles. Then

```
a + 2t + u = b           u = 0 or u ≥ 3
3 ≤ 3a + u
```

If a is zero then the active set has odd size with no fixed point, so it has at least three positions on longer cycles. For positive a the term 3a suffices.

Every B row is inactive at four labels and changes exactly four times on its 52-lap. Hence

```
168 ≤ 3Σa + Σu = 16b
b ≥ 11                 q ≥ 176
```

This conflicts with q=168 on every table in the minimal case. Every table without row transpositions and with fewer than 176 corners must therefore have W at least 18.

# 20   Paying for the exceptions

For an arbitrary table first apply the first inequality of §4 at each label. Each transposition in a row accounts for two turn fixed points, so

```
q + 6F ≥ 168
```

If F=0 and W < 18, §19 gives q ≥ 176. If W is at least 18, four times W supplies the nine units needed for each of eight missing corners. If F is positive, an additional 72F suffices. Together these give

```
4W + 9q + 126F ≥ 1,584
```

Of the coefficient 126, the first 54 correct the corner count for transpositions, while 72 cover tables outside the isolation argument. The inequality allows positive P.

# 21   From three tables to the whole graph

Let E sum e over rooted triples. The global cancellation of §7 and the correction of §13 give

```
333Q + E = 9H + 15L + 360P + 27S
```

Each triple enters three tables, so ΣW=3E+27S. A corner enters only its own side table, so Σq=L. A Petersen copy has ten roots, each entering three tables, so ΣF=30P.

By §20 we obtain

```
12E + 108S + 9L + 3,780P ≥ 1,584T
```

Substitute E and simplify to get

```
36H + 63L + 144S + 2,700P ≥ 129,405,276,000
```

If all triples split, so S=0, division by nine gives

```
4H + 7L + 300P ≥ 14,378,364,000
```

# 22   Eliminating single laps

Sections 4 and 6 give

```
3S ≤ 815Z          10Z ≤ L−L₀+300P
144S ≤ 3,912(L−L₀+300P)
```

Replace 144S in §21 by this upper bound and divide by three.

```
12H + 1,325L + 392,100P ≥ 1,179,461,556,000
```

At P=0 and L=L₀ all turns and triple permutations are even. Every table has 168 corners and must pay at least 18, so E ≥ 6T globally. Consequently

```
H ≥ 37Q − 5L₀/3 + 2T/3
  = 2,066,155,000 + 3,458,000
  = 2,069,613,000
```

The last 3,458,000 comes from restricting the active sets. The parity recovery and the single-triple cost alone do not supply this term.

# 23   What changed at the endpoint?

At P=0 and L=L₀, Study 903 bounded score-37 triples by half the population. Section 6 reduces their number to zero and excludes score 38 as well. Combined with Study 902 §26, the interval under these conditions is now

```
2,069,613,000 ≤ H ≤ 9,578,314,200
```

The previous lower endpoint was 1,953,770,000. The gain requires equality for L. Away from that endpoint eliminating S weakens the estimate quickly. Both bounds of Study 903 should be retained.

For arbitrary P either of the following strict tests implies at least one Petersen copy.

```
36H + 63L + 144S < 129,405,276,000
12H + 1,325L < 1,179,461,556,000
```

Neither test has been forced. A further question is whether the five tables through the same long pentagon can all support many single laps and how many odd triples must split into at least three laps.

# 24   Formal scope and replay

Lean 4.19.0 imports only Std. The 73 theorems cover sign arithmetic, agreement capacity, lap cases, partition costs, recovery of the exceptional row, active-set counts and both global lines.

The explicit inputs include Lap, Reading, Layout, Turn, Table, Flag and Census. Constructing them from the graph still uses written arguments. These include sign multiplication under arc reversal, run extraction from actual words, pairing reverse runs, restricting the turns at active labels and double counting the endpoint switch. Formalization from the bare Moore graph axioms remains incomplete.

The independent script checks 451,276 turn cycle types, 504,378 nonconstant track profiles and 75,547 period partitions allowing transpositions. It also tests small tables and rotations of five matchings. These are not an exhaustive search of host graphs.

Earlier arguments are in Study 359 §1, Study 902 §§6, 10–12, 26 and Study 903 §§2–7. See README.md for replay.
