# A global bound on branch reuse

*Study 901   ·   Propagation at four and equality at six*

Zijia Zhang  ·  2027-01-02  ·  Working paper, not peer reviewed

Research, writing and formalization assisted by ChatGPT.

Suppose a degree-57 Moore graph of diameter two contains no Petersen subgraph. At each root and triple of branches, matchings split 168 positions into tracks. One outside branch supplies the reverse pair at each position. Each track may separately select its most frequent branch.

Write N for the number of positions and H for the total covered by these choices. We prove

```
18H ≤ 11N          H ≤ 9,763,086,666
H / 95,095,000 ≤ 308 / 3
```

A frequent branch at period four forces long constant runs on neighbouring triples. Each such run leaves positions that must change branch.

At the local equality of Study 900 we also prove that six remaining indices form a single six-cycle. Both conclusions still allow a zero Petersen count.

# 02   Three matchings at a root

Fix a root v. Call its 57 neighbours branches or parents. The children of A are its 56 neighbours other than v. A shared child would give a square, and an edge between siblings would give a triangle.

The graph has 3,250 vertices. Distinct nonadjacent vertices have a unique common neighbour. For a child x of A and another parent B, this neighbour is a child of B. Interchange A and B to obtain a perfect matching between their child sets.

```
A → B → C → A        56 indices
```

Take an unordered triple. Following the displayed direction gives a permutation on the 56 children of A. Each s-cycle yields a track of 3s distinct children. Call s the period. Reading backwards gives the same track.

Period one gives a triangle. At period two opposite children on a hexagon share a parent. The three parents and root complete a Petersen subgraph, so s ≥ 3.

# 03   Independent choices on the tracks

Write xᵢ for the children in order and Rᵢ for their parents. Indices wrap modulo 3s. The reverse test takes the common neighbour dᵢ of xᵢ and xᵢ₊₄. They belong to different branches. The first has mate xᵢ₊₁ in the second branch, so the test is defined.

The middle dᵢ lies at distance two from v. It cannot be a parent or a child in either endpoint branch. In the third branch the two mates xᵢ₋₁ and xᵢ₊₅ differ. Thus the parent Dᵢ of dᵢ is one of the 54 outside branches.

```
n = 3s        h = max over D of # { i : Dᵢ = D }
m = # { i : Dᵢ₋₁ = Dᵢ }
```

Call Dᵢ a colour. Choose any most frequent colour on each track. None of n, h and m depends on direction or origin. Sum h to get H. Using one colour per triple gives coverage at most H as well.

# 04   Tests four steps apart

If Dᵢ and Dᵢ₊₄ both equal D, the two middles both meet D and xᵢ₊₄. They coincide, giving one neighbour of the three children below.

```
xᵢ          xᵢ₊₄          xᵢ₊₈
```

At period three the outer children are adjacent, so the two tests cannot agree. At period four one more step of size four returns to the start, so all three tests then agree.

For s ≥ 5, a third test of colour D would make one middle meet xᵢ and xᵢ₊₁₂. These distinct children already share a parent, giving a square. For the indicator eᵢ of any colour we have

```
eᵢ + eᵢ₊₄ + eᵢ₊₈ ≤ 2        3h ≤ 2n
```

The second inequality follows by summing over starts. We call tracks with s ≥ 5 long. This is the spacing argument of Study 883 §7 and Study 900 §21.

# 05   The two readings of a grid edge

Use base edge vA with A = Rᵢ. The other branches at v are rows, the children of A are columns and each cell is the row and column labels' common neighbour. Set B = Rᵢ₊₁ and C = Rᵢ₊₂. Read the diagonal edge from top left to bottom right.

```
          xᵢ          xᵢ₊₃
B         xᵢ₊₁        xᵢ₊₄
C         xᵢ₋₁        xᵢ₊₂
σ(B) = C      σ⁻¹(B) = Dᵢ      σ(C) = Dᵢ₋₁
```

The column matching gives the row permutation σ. The edge entering the top right starts at dᵢ. The one leaving the bottom left ends at dᵢ₋₁. Hence the period at A is three exactly when the colours agree.

The oriented base and unoriented cell edge recover the initial triple and a unique track position. Switching ends is an involution. With M the population of period three, Study 883 §4 thus gives

```
Σ m = M
```

# 06   Four branches at twelve hits

Call a period-four track special if all twelve colours are D. Number its children 0 through 11, with parents A, B, C by residue modulo three. Section 4 forces the four D children below. Each row lists one child and its three mates.

```
12     0     4     8
13     1     5     9
14     2     6    10
15     3     7    11
```

All six matchings close on these four sets. Every choice of three branches gives a special track. The next rows read ABD, ACD and BCD, with the last entry joined to the first.

```
0   1  13   9  10  14   6   7  15   3   4  12
0  11  15   3   2  14   6   5  13   9   8  12
1   2  14  10  11  15   7   8  12   4   5  13
```

Each pair four steps apart has a common mate in the omitted branch. Thus closure here also determines the colours.

# 07   Contacts on a period-three track

Switch ends at every position of a special track as in §5. The receiving track has period three. Its nine comparisons split into three arms of three according to the branch of the base edge.

A single contact fills its arm. The three transitions of the row permutation on B, C, D correspond to the three special tracks through A in §6.

We use the one-arm lemma of Study 883 §11. To recall the argument, two filled arms give a five-child window with both arms on its six-vertex core. The other core neighbour of each of the two special centres has period three.

Together with the receiving centre this marks all three alternating core centres with period three. By the chord test of Study 881 §7 the corresponding three chords would form a triangle. We need only this one-arm bound and the full-arm property.

# 08   Four hits exclude a special contact

Read a colour on the nine positions of period three in steps of four. Section 4 forbids consecutive hits in this order. An independent set on a nine-cycle has size at most four. At four hits exactly one gap contains two vacancies and each other gap contains one.

```
0   4   8   3   7   2   6   1   5
```

The four hits are consecutive in the original order since two strides of four move back one. The three adjacent agreements occupy all three arms and switch to period three. No arm can receive a full set of special period-four contacts.

Let p count period-three tracks with maximum four, and S count positions of special tracks. Each remaining nine-point track receives at most three special contacts. Thus

```
S ≤ 3(M/9 − p)          3S + 9p ≤ M
```

This charges the extra cost of four hits in addition to the previous inequality 3S ≤ M.

# 09   High frequencies at period four

Arrange twelve positions by residue modulo four. By §4 each column is constant or has three different colours. A fixed colour occurs zero, one or three times in a column. The following sorted profiles exhaust the loads above eight.

```
h       columns       min m
12      3  3  3  3      12
10      3  3  3  1       8
 9      3  3  3  0       6
```

On any track let z count consecutive pairs missing the chosen colour at both ends. The number hitting that colour at both ends is 2h − n + z. All these pairs agree, hence

```
2h + z ≤ n + m
```

Let t and r count tracks with maximum ten and nine respectively. The dominant colour D is unique in both cases. We first transfer the ten-hit condition to other tracks.

# 10   Ten hits force two runs of eight

Rotate so the first three columns are all D and only position 3 hits D in the last. Keep the labels of §6. The mates of 12, 13 and 14 are unchanged. Child 15 meets 3 and 7, and child 16 meets 11. Matching uniqueness makes the labels distinct.

Each pair of rows gives a track segment and the middles for its eight pairs four steps apart. The first omits B, the second A.

```
11   0  12   8   9  13   5   6  14   2   3  15
10   1   4   7  10   1   4   7
11  10  14   2   1  13   5   4  12   8   7  15
 0   9   6   3   0   9   6   3
```

The twelve children are distinct. Endpoints 11 and 15 are not adjacent since 11 has D mate 16. Both periods are at least five. Nine consecutive hits violate §4, so both runs of eight are maximal.

# 11   Recovering the source of a run

Fix the root and a maximal run of eight on a target track. It fixes twelve consecutive children. Reversing interchanges the endpoints. For an output of §10 the eight middles recover four children of the omitted branch.

Four children in each of four branches are now known. The outside colour D of the source triple must be the parent of one of the two endpoints. Choosing the endpoint fixes the other three branches and their four children each.

If those twelve children support a source track, following the matchings gives a unique unoriented cycle. There are at most two possible sources per run. Let u count maximal runs of eight on all long tracks. We obtain

```
2t ≤ 2u                  t ≤ u
```

Different maximal runs on one track are distinguished, but the two readings of a run are identified. Normalize each source once. Its two targets use different triples.

# 12   A unique source at nine hits

When the last column misses D entirely, the D mates of 3, 7 and 11 are distinct children 15, 16 and 17. Normalize once and use just one segment on ABD. Here are thirteen children and the C witnesses for the seven interior tests.

```
15   3   4  12   0   1  13   9  10  14   6   7  16
     2   5   8  11   2   5   8
```

The extra tests join 15 to 0 and 10 to 16. Both 0 and 10 have C mate 11, whose D mate is 17. This proves maximality. Thirteen distinct children force a long track.

The seven-run alone shows the eleven interior children, four each in A and B but only three in D. The middles recover four children in C. The deficit singles out D and fixes the source uniquely. With w the total number of maximal seven-runs,

```
r ≤ w
```

# 13   Four forced misses after a run

Consider a maximal run of length k equal to seven or eight on a long track, starting at zero. After eight hits the next four positions must miss that colour, since stepping back four and eight lands inside the run. For seven, maximality excludes the first position and spacing excludes the next three.

If the run has the chosen colour, charge three double misses in the next four positions. Otherwise use positions 3 through 6 inside the run.

```
chosen      k, k+1, k+2    →    k−3, k−2, k−1
other       3, 4, 5        →    0, 1, 2
```

The arrows translate every charged start back three places into its own run. Maximal runs are disjoint and translation is bijective, so charges do not overlap. Using local values of u and w gives

```
z ≥ 3(u+w)            m ≥ 7u + 6w
```

The second inequality counts internal agreements. The two separate inequalities may use the same pair.

# 14   A weighted inequality on one track

Restrict M and S to one track, counting its period-three positions and special positions. Let a count special contacts received. Use local indicators for p, t, r and count u, w only on long tracks.

```
18h + 3p + 16u + 15w + 3a + 4M
                 ≤ 11n + 4m + 3S + 16t + 6r
```

At period three with h ≤ 3, the left is at most 54 + 9 + 36. At h = 4 we have a = 0 and m ≥ 3, reducing the test to 111 ≤ 99 + 4m.

For period four, substitution of the three rows of §9 gives 216, 180 and 162 respectively on the left, attained on the right at the listed minima. For h ≤ 8 use 12h ≤ 96 and 6h ≤ 36 + 3m.

For long tracks add the next three lines.

```
12h                ≤ 8n
 6h + 9u + 9w      ≤ 3n + 3m
      7u + 6w      ≤ m
```

# 15   Summing over the graph

Every special position gives one received contact, so globally Σ a = S. The total number of adjacent agreements is M. These terms cancel on summing §14. All letters now denote graph-wide totals.

```
18H + 3p + 16u + 15w ≤ 11N + 16t + 6r
18H + 3p + 9r + 16(u−t) + 15(w−r) ≤ 11N
```

Sections 11 and 12 make both differences nonnegative. In particular, four hits at period three and nine hits at period four give further deductions.

```
Q = 3,250 × (57 × 56 × 55 / 6) = 95,095,000
N = 168Q = 15,975,960,000
H ≤ floor(11N / 18) = 9,763,086,666
N − H ≥ 6,212,873,334
```

Q counts rooted unordered triples. The last line counts positions missed by the chosen colours. A branch or vertex may recur in many tests.

# 16   A distributional consequence

Let Hᵢ sum the track maxima within triple i. Independent choices cover at least as much as the best single colour over the 168 positions. Only 54 outside colours are available, so Hᵢ ≥ 4.

```
H / Q ≤ 308 / 3 = 102 + 2/3
```

Let b count triples with Hᵢ at most 102. Each remaining triple covers at least 103 positions. The following calculation gives at least 320,186 triples that each miss at least 66 positions.

```
4b + 103(Q−b) ≤ H ≤ 9,763,086,666
99b ≥ 31,698,334         b ≥ 320,186
```

A global average permits exceptional triples of high concentration. In particular 102 cannot be substituted as a pointwise upper bound in the equality setting of Study 900. We turn to that local problem next.

# 17   Equality on eighteen indices

We now use the local conclusion of Study 900 §§18–22. At cost J = T + E equal to 520 for the three batches, the third tip yields a permutation preserving eighteen indices and the other thirty-eight. We only require this invariant split.

Fix one outside branch D. In a part with k indices and f four-cycles the remaining length is zero or at least three. Section 4 gives

```
load ≤ 12f + 2(k−4f)
k       max f      max load       remainder
18        3           48              6
38        8          108              6
```

Equality at either cap requires every four-cycle to be special in colour D and the last six indices to contribute twelve hits. Two three-cycles give at most eight by §8. A single six-cycle is forced.

At a total of 156 the same D attains equality in both parts. We make no assumption of attainability.

# 18   The misses must be consecutive

On eighteen positions, stride four produces separate nine-cycles on even and odd indices. Each consecutive triple has at most two hits. Twelve in total forces six on each cycle and equality in every three-term bound. Subtraction gives invariance under a shift of twelve, hence also under six.

There is one even and one odd miss modulo six. If opposite, rotate to misses 0 and 3. Hits at 1, 5, 10 and 14 merge their middles in pairs by §4 and give the hexagon

```
x₁    d₁    x₉    x₁₀    d₁₀    x₀    x₁
```

The middles differ since otherwise there is a triangle. Opposite pairs have parents R₁, D and R₀. Adding the root completes Petersen, as in Study 883 §17. The only remaining pattern up to rotation is

```
1 1 0 0 1 1      1 1 0 0 1 1      1 1 0 0 1 1
```

# 19   Four readings of the six-cycle

Again the residue modulo three labels the parent. Merging pairs of hits at spacing four gives the following mates of the six D children. Each triple uses one child in each of A, B, C, so the D children are distinct.

```
18     0  4  8          21     7 11 15
19     1  5  9          22    12 16  2
20     6 10 14          23    13 17  3
```

All six matchings close on these twenty-four children. Read ABC from 0 to 17. The other tracks, in order ABD, ACD and BCD, are

```
0  1 19  9 10 20  6  7 21 15 16 22 12 13 23  3  4 18
0 17 23  3  2 22 12 11 21 15 14 20  6  5 19  9  8 18
1  2 22 16 17 23 13 14 20 10 11 21  7  8 18  4  5 19
```

In every row exactly twelve pairs at spacing four share a mate in the omitted branch. The other six pairs must use parents outside these four.

# 20   Two cycles of residual pairs

Join the endpoints of each test left over from the four readings by an auxiliary edge. Each edge represents a test with nonadjacent endpoints in the host graph. Direct lookup in §19 gives the cycles below, including wraparound.

```
 0  14  19  16   6   2  21   4  12   8  23  10
 1  15   5  22   7   3  11  18  13   9  17  20
```

Starting with the first edge of either row, the omitted parents of the source triples read D, B, A, C three times. The cycles are disjoint. Their twenty-four distinct edges exhaust the tests.

Edge colours in the figure indicate the omitted original branch.

# 21   A fifth branch can take at most half

Take three consecutive auxiliary vertices a, b, c. By §19, a and c already share an internal neighbour. For instance 0 and 19 share 1. In order of starting index the internal middles for the two rows are

```
 1  15   5  22   7   3  11  18  13   9  17  20
19  16   6   2  21   4  12   8  23  10   0  14
```

If a,b and b,c both use a fifth branch E, their middles both meet E and b, hence coincide. That child of E would be a second common neighbour of a and c, giving a square.

Thus E takes at most six edges on each twelve-cycle, with equality only by alternation. The total cap is twelve. At twelve, the order in §20 leaves only two sorted distributions over the four original triples.

```
(6, 6, 0, 0)             (3, 3, 3, 3)
```

# 22   Counting the full equality pattern

Let F count triples with eleven special four-cycles and two six-cycles of §19, all using the same fourth branch D. This includes all triples attaining 156 in §17. The blocks are disjoint even in D by the matching from A to D.

These blocks cover all 56 children per branch. Sections 6 and 19 force the pattern on all four triples. Each triple determines its fourth branch since two branches cannot each cover 156 positions. Thus F is divisible by four.

Each such triple gives 132 special positions and no period-three positions. Elsewhere there are at most seventeen three-cycles per triple, since eighteen leave two indices. Section 8 gives

```
396F ≤ 3S ≤ M ≤ 153(Q−F)
61F ≤ 17Q             F ≤ 26,501,884
```

This cap applies to the stated decomposition. Other triples with load at least 156 need not have that decomposition.

# 23   What remains for Petersen

The global bound uses no area threshold, three-batch selection or equality for J. It gives a sufficient test. A separate deduction of the following inequality from the Moore conditions and zero Petersen assumption would be a contradiction.

```
H ≥ 9,763,086,667
```

The local result indicates the difficulty. The two twelve-cycles limit one further branch to half the tests, but there are 53 choices of a fifth branch at a root. Several branches might divide the residual edges among themselves. The present argument permits that allocation.

One concrete next question fixes four branches and a fifth, then compares the matchings to the fifth from both six-cycles and the other eleven special blocks. It requires control of links across blocks or sufficiently many forced agreements on other tracks.

We have proved neither positivity of the Petersen count nor realizability of the equality structures.

# 24   Verification and dependencies

P901.lean uses Lean 4.19.0 and Std. Its 61 theorems include reused graph lemmas. Formal results cover matchings, Petersen embedding, spacing, nine-position words, finite charts and their paths in the host, residual cycles, track inequalities and summation with incidence data.

Face.form lists the track inputs. Theorems concentration and degree57 require the switching identities and two injection records. The paper supplies their construction from the graph, the source recovery and the arm argument. Formalization from the graph axioms to the global result remains incomplete.

The independent check.py rebuilds finite matching graphs, enumerates nine-position partitions, twelve-position hit sets and tight eighteen-position masks, and checks 308,832 long-track counts. Computation does not supply the incidence construction.

Series references are Study 881 §7, Study 883 §§4, 7, 10, 11, 17 and Study 900 §§18–22. See README.md and build.log for reproduction and individual dependencies.
