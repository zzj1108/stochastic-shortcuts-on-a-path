# Sparse odd transports and the zero case

*Even tables, six-step walks and an alternating group\*

Zijia Zhang  ·  2026-12-30  ·  Working paper, not peer reviewed

Research, writing and formalization assisted by ChatGPT.

Consider a simple strongly regular graph with parameters (3250,57,0,1). Let O count unordered separated triples with odd transport. The even-table hypothesis requires an even count of odd permutations on each table. It permits positive O.

## Theorem 1    A gap and a small support

Sections 4–5 define m by minimizing the number of negative host edges. Under the even-table hypothesis, positive O is at least 1,664,300. The threshold in Study 853 under the same assumptions was 813,000. We prove more.

```
0 < O < 3,076,700   ⇒   m ∈ {5,6,7,8,9}
```

After reordering the neighbourhoods, all matching signs in this range are determined by one simple host cycle of length m. A matching is odd exactly when its two-step path uses one edge of this cycle. Section 9 lists the ten remaining positive candidates. Zero corresponds to empty support.

## Theorem 2    A local model at zero

At O zero and with no Petersen copies, a single Latin table must pass three sign tests. We construct a Latin square of order 56 passing these tests, with no transpositions in its disjoint row cycles, whose rows generate the full alternating group A₅₆. This demonstrates compatibility of these local conditions.

Neither result constructs the host or proves that a Petersen copy must exist. Section 16 specifies the machine-checked scope.

# 1  Transports and two kinds of tables

Adjacent vertices have no common neighbour. Distinct nonadjacent vertices have a unique common neighbour called their centre. Thus there are no triangles or quadrangles. Let A denote adjacency and J the all-ones matrix.

```
A² = 56I − A + J                 AJ = 57J
```

## Bijections of neighbourhoods

On a nonedge uv, the map F(u,v) from N(u) to N(v) fixes the centre z and sends each other x to the centre of x and v. Uniqueness gives the inverse by reversal. Choose neighbourhood orders and let b(uv) be one for odd sign. Changing the parity of one order flips every incident nonedge bit. We call this switching.

An independent triple is central if it shares one centre and separated otherwise. Its composed transport has bit equal to the sum of its three b bits modulo two. Cyclic rotation or reversal preserves the cycle type. Removing fixed points leaves a derangement on 56 letters for a central triple and on 54 for a separated triple.

## Counting units

Each nonedge has 3135 independent third vertices. Its 55 central choices plus one identity row form the Latin square of Section 12. The remaining 3080 separated choices make up the counting table. Let rᵢ count odd permutations there and P count vertex sets inducing a Petersen graph.

```
∑ rᵢ = 3O           # tables = 5,187,000
```

# 2  Recovering signs on directed edges

Work over the binary field, using Study 352, revised Study 621 and Sections 8 and 14 of Study 853. Extend b by zero on host edges and the diagonal. Write d for its row sums. On an arc zu let D(zu) be the row sum of u in b restricted to N(z), and put zero elsewhere. Write B=D+Dᵀ.

For a nonedge uv centred at z, let C(uv) be the parity of its 55 central choices with odd transport. Summation, the three-sign identity of the Latin square of order 56 and removal of central terms give respectively

```
b(uv) = C(uv) + D(zu) + D(zv)
C(uv) = (Ab+bA)(uv) + D(uz) + D(vz)
r(uv) = C(uv) + B(zu) + B(zv) + d(u) + d(v)    mod 2.
```

Assume every r even. Sum the third equation on three neighbours of z. Their C bits sum to zero, as do their b bits by the first equation. All central transports are therefore even and C vanishes.

Set g(zu)=D(zu)+d(z). The nonedge bit is the sum of the two bits out of its centre. The sum of opposite arc bits is constant around every vertex and hence globally constant by connectivity.

```
b(uv) = g(zu)+g(zv)              g(zu)+g(uz) = λ
```

The Latin identity uses the actual matchings. Arbitrary signs assigned to triples would not justify this step.

# 3  From odd triples to few negative pairs

Minimize the number of negative nonedges over all switches and denote the minimum by k. We use every possible basepoint to relate k to O. Call an independent triple with odd sign an odd face. Since central faces are even there are O odd faces altogether. Write Oₓ for those containing x.

## One basepoint at a time

Fix x and switch all nonedges out of x to positive. There are exactly Oₓ negative pairs outside the closed neighbourhood. For each neighbour a, exactly 3136 exterior points are nonadjacent to a. Switch at a to keep at most 1568 negative links to them. These choices for different a are independent.

Take one vertex of each sign and discard adjacent pairs. At least s(3136−s−57) pairs remain. Each either makes an odd face with a or is itself a negative pair and makes an odd face with x. Hence

```
1511s ≤ s(3136−s−57) ≤ Oₐ+Oₓ.
```

Let F sum these s over all ordered adjacent x,a. At most 1596 negative pairs lie in N(x). Sum over basepoints, using that each vertex occurs in 57 neighbourhoods.

```
1511F ≤ 114 × 3O          3250k ≤ 3250 × 1596 + 3O + F
O < 3,076,700   ⇒   k ≤ 4650
```

# 4  Moving the signs back to the host

Assume for now that O is below 3,076,700. Recover g as in Section 2 for orders attaining k. At vertex x let zₓ be the majority outgoing bit and tₓ the minority count. There is no tie since 57 is odd. Each negative nonedge crosses the cut at its unique centre.

```
k = ∑ tₓ(57−tₓ) ≥ 29t             t = ∑ tₓ ≤ 160
```

## Excluding opposite directions

If λ=1, every edge with equal majority bits consumes at least one minority incidence. Each pentagon has such an edge. Every edge lies on exactly 56² pentagons, obtained by choosing one further neighbour at each end and the unique common neighbour. There are 58,094,400 pentagons, too many for 160 edges to meet them all. Thus λ=0.

Now g is symmetric. Complement all bits if necessary so that at most 1625 vertices have majority one. Let j count them. At most t edges cross the sides. Every opposite-side vertex pair uses one crossing edge on its unique shortest path. Each edge serves at most 1+2×56 pairs. The j vertices send out at least j(58−j) edges by simplicity.

```
j(3250−j) ≤ 113t           j(58−j) ≤ t          j ≤ 2
```

Every negative edge except those internal to these j vertices costs a minority incidence. There are at most 161 negative edges.

# 5  Two triples on each hexagon

For symmetric signs, switching adds the two endpoint bits to each edge xy. This induces exactly the corresponding nonedge switch on b. Choose a switch minimizing the number m of negative host edges. Write H for the negative subgraph and its adjacency matrix, with degrees hₓ. No single vertex switch now reduces m.

```
m ≤ 161                 hₓ ≤ 28
```

## The factor relating faces and cycles

A separated triple alternated with its three pair centres gives a simple hexagon. The centres are distinct, and short cycles forbid chords. Conversely both alternating triples of a hexagon are separated, since a central triple would have all three pair centres equal.

By the symmetric edge representation, each of these two triples has parity equal to the parity of the number of negative cycle edges. A negative hexagon contributes two odd faces. Each two-edge path lies on 3080 hexagons and each edge on 172,480.

## Pairwise coincidences

Incident edges occur together 3080 times. If disjoint edges have a connector between endpoints, it must lie in the hexagon, specifying a three-edge path. The 56 three-step paths between its endpoints include the path itself, leaving at most 55. Without a connector, each of the two opposite placements has at most one completion by unique common neighbours.

The three-step paths are the matching edges between the two neighbourhoods away from their centre. Once one path is fixed, each other path meets it only at the endpoints. For incident edges, the 3080 choices are separated third vertices specifying a hexagon through the given two-edge path.

# 6  From 161 edges to ten

Let a count ordered incident pairs of distinct negative edges. A hexagon containing s negative edges has odd indicator at least s−s(s−1). Sum over hexagons using both bounds of Section 5 and count each negative hexagon twice in O.

```
a = ∑ hₓ(hₓ−1)
344960m ≤ O + 6050a + 110m(m−1)                       (1)
```

## Pricing incident pairs by endpoint degrees

Each negative edge xy satisfies (28−hₓ)(28−hᵧ) ≥ 0. On summing along negative edges, the sum of endpoint degrees is the sum of squared degrees. The sum of degree products over all unordered distinct pairs is at most half the square of the degree sum. Thus

```
28(a+2m) ≤ 784m + 2m².                                  (2)
```

First use m² ≤ 161m in (2) to obtain a ≤ 38m. Substituting in (1) gives O ≥ 97460m, hence m at most 31. Using m² ≤ 31m next gives a ≤ 29m and O ≥ 166210m, so m is at most 18.

Now the elementary a ≤ m(m−1) is stronger. The resulting quadratic increases on the integers from 11 to 18 and its first value already exceeds our threshold.

```
O ≥ 6160m(57−m)           6160 × 11 × 46 = 3,116,960
```

Our symmetric signing has at most ten negative edges. No assumption on the Petersen count was used.

# 7  Even degrees force a single cycle

Let f be the vector of degree parities in H. In our current switch, each nonedge bit is the sum of the two edge bits at its centre. Summing on the 57 neighbours of a centre z gives, in the notation of Section 2,

```
D(zu) = g(zu) + f(z)             d(u) = f(u) + (Af)(u)
B(zu) = f(z) + f(u)              r(uv) = (Af)(u)+(Af)(v)  mod 2.
```

The second equality uses uniqueness of centres. All r are even, so Af is constant on each neighbourhood and hence everywhere. Nonadjacent vertices share a centre, and adjacent vertices can be compared via a vertex nonadjacent to both.

The support of f has at most 20 vertices and its neighbourhoods cannot cover the host. Thus Af vanishes. If the support contains x, each neighbour of x needs a second support vertex. They must all be distinct by the absence of quadrangles, giving at least 58 support vertices. This is impossible.

## Excluding ten edges

Every degree in H is even. Decompose it into edge-disjoint simple cycles of length at least five. With ten edges there are at most two cycles and degree at most four. Thus a ≤ 6m and (1) gives exactly the threshold.

```
O ≥ 344960 × 10 − 6050 × 60 − 110 × 90 = 3,076,700
```

Below the strict threshold the negative edges are empty or form one cycle of length five to nine. Any host chords of this cycle remain present as positive edges.

# 8  A sixth trace on at most nine coordinates

Write G=A−2H. Removing an immediate reversal from a closed walk preserves sign. A nonsimple closed walk of length six splits at a repeated vertex into shorter closed walks. The absence of triangles and quadrangles forces positive sign in this case. Each negative hexagon has two directions and six starting positions, with difference two per traversal.

```
tr(A⁶−G⁶) = 24 × # negative hexagons = 12 · O
```

## Eliminating unknown exterior adjacency

Restrict to the negative cycle vertices. Let C be the full induced host adjacency there and E the cycle adjacency. Let Rⱼ be the principal block of the jth power of A. It can differ from the jth power of C. The strong regularity relation of Section 1 gives

```
R₀ = I           R₁ = C          Rⱼ = 56Rⱼ₋₂ − Rⱼ₋₁ + 57ʲ⁻² J
```

Put Bⱼ=ERⱼ and let Zⱼ be the principal block of H times Gʲ. Telescope the difference of powers at the first differing factor. Every occurrence of H restricts both adjacent indices to the cycle.

```
Zⱼ = Bⱼ − 2 ∑(0 ≤ i < j) Zᵢ Bⱼ₋₁₋ᵢ
3 · O = 3 tr(B₅) − ∑(0 ≤ i ≤ 4) (5−i) tr(Zᵢ B₄₋ᵢ)
```

The last equation follows by summing the six terms tr(HGʲA⁵⁻ʲ). The term indexed by i occurs for j from i+1 through five, giving the factor 5−i.

# 9  Ten positive candidates

Number the cycle vertices from 0 to m−1. A chord must have both cyclic distances at least four to avoid a triangle or quadrangle. Lengths five to seven are chordless. At lengths eight and nine a chord joins i to i+4 modulo m. In this table i denotes that chord.

```
m       chords           labelled cases       O
5          —                         1                     1,664,300
6          —                         1                     1,997,136
7          —                         1                     2,329,964
8          —                         1                     2,662,784
8          0                          4                     2,661,968
8          0,2                       2                     2,661,120
9          —                         1                     2,995,596
9          0                          9                     2,994,788
9          0,2                       9                     2,993,964
9          0,3                       9                     2,993,964
9          0,3,6                    3                     2,993,132
```

## Completeness

For length eight, consecutive labels among the four possible chords create quadrangles, leaving at most two opposite chords. For length nine, cyclic label distance one makes a quadrangle and four makes a triangle. Only distances two and three remain. Three chosen labels have gaps at least two summing to nine. Except for 3,3,3 a pair has distance four. Four or more labels are impossible.

There are eleven types up to dihedral symmetry, with one numerical coincidence. The 41 labelled cases satisfy the local checks used here. Global realization remains open.

# 10  An excluded interval for corrections

Continue with even tables and O below 3,076,700, using Section 7. Write S for the negative nonedges and sₓ for their degrees. This S comes from minimizing negative host edges. It need not minimize negative nonedges. Each cycle vertex gives a cut of two against 55 in its neighbourhood, so

```
|S| = 110m                         sₓ ≤ 112.
```

An exterior point sees at most nine cycle vertices, each contributing two. A cycle point gets 55 negative pairs at each of its two cycle neighbours and at most two more from one chord. With no negative edges all these counts vanish.

## A test for each table

If uv is outside S an odd separated face requires another negative pair, so r is at most 224. For uv inside S an even face requires another negative pair. Removing the two counts of uv itself gives r at least 3080−222.

```
r ≤ 224     or     r ≥ 2858
δ = r − 1540 − p                 δ = 0   ⇒   p ≥ 1318
```

Here p counts Petersen copies through this pair and δ is the correction from Study 853. If P is below 1318 all 5,187,000 corrections are nonzero. If P=0 exactly 110m corrections are positive and all others negative. Positive corrections are at least 1318 and negative ones at most −1316.

When both O and P vanish every correction equals −1540. This endpoint needs separate study.

# 11  Improved bounds on total weight

Assume even tables and positive O in this section, with no upper restriction on O. For each separated triple let t count transpositions and ε denote parity, giving w=t−1+ε. Sum absolute weights for W or clip each at four for K. Write U for the sum of t on odd faces. Sections 3–5 of Study 853 give

```
146U ≤ 231O              5K + 30P + 5O − 2U ≤ 34,614,580,000
15W + 130P + 15O − 2U ≤ 116,603,760,000
```

In the small range every odd face contains a negative pair. Each pair has transposition budget at most 1540, giving U ≤ 1540×110m. Split Section 9 into m=5 and the remaining m at most nine with O at least 1,997,136. We obtain

```
5O − 2U ≥ 6,627,500               15O − 2U ≥ 23,270,500.
```

For O at least 3,076,700 the second deduction follows from the fan bound. The first follows directly at four million. In between minimize negative pairs as in Section 3, giving k ≤ 5600 and degrees at most 1596. Use Section 6's degree estimate and pair subtraction on independent triples.

```
1596 ∑ s² ≤ 1596² k + 2k²             ∑ s² ≤ 1604k
O ≥ 3135k − ∑ s(s−1) ≥ 1533k          U ≤ 1540k
```

Both deductions thus persist. Using evenness of W yields

```
K + 6P ≤ 6,921,590,500                W ≤ 7,772,032,632
```

# 12  Returning to zero odd transports

If O=0, Sections 7–9 give m=0. Choose neighbourhood orders so that all maps F are even. Now assume P=0 as well. Which conditions must hold together at one table?

## Three directions of parity

Fix a nonedge uv with centre z. Index rows by t in N(z) except v. Columns and symbols range over N(v) except z. Row u is the identity. Each other row Pₜ follows the three matchings from v to u to t and back to v, deleting z. All are even. The outputs at a fixed column b are distinct, giving a Latin square.

The column map from t to Pₜ(b) follows z to [u,b] to v and swaps outputs z and b. Here [u,b] is the centre of u and b. The map from t to the preimage of b in row Pₜ follows z to b to u to v. Both delete v mapping to z, so their deletion offsets agree.

Thus column maps have a common sign and symbol maps the opposite common sign. Reordering rows makes columns even and symbols odd. By Section 2 of Study 853 a transposition in any nonidentity row would give a Petersen copy and is therefore forbidden.

Study 446 imposed pointwise coverage and a common row sign. We include both transverse sign tests and the row group as well.

Equivalently, fix b and send each image of b in a row to the preimage of b in that row. The resulting permutation is odd. The identity row fixes b, while any other fixed point would record a transposition in a row. Deleting b leaves an odd derangement of 55 letters.

# 13  A Latin square with two modifications

Use the following eight rows Qᵢ on eight letters, listing the images in order starting at zero. Every row and column is even, every fixed-symbol map from row to column is odd. The first row is the identity. Other rows have no cycles of length one or two.

```
Q₀   01234567         Q₁   12045673         Q₂   20156734         Q₃   34617250
Q₄   45701326         Q₅   56370142         Q₆   67423015         Q₇   73562401
```

## Lifting to 56 letters

Rows are indexed by (h,i), with inputs (x,y). First coordinates are modulo seven, second coordinates range from zero to seven. Normally send (x,y) to (x+h,Qᵢ(y)). Make exactly two changes.

When i=y=0 and h belongs to 1,2,3 replace the shift h according to the cycle 1 → 2 → 3 → 1.

When h=6, x=0 and i belongs to 0,1,2 replace the index of Q according to the cycle 0 → 1 → 2 → 0.

The first change replaces a translation on one seven-point fibre by another. The second replaces an even row by another on one eight-point block. Rows stay even. The first keeps y fixed and shifts by a nonzero amount. The second always adds six to the first coordinate. Other nonidentity rows avoid short cycles by their shift or by the seed.

Without the changes the row group preserves the partition into seven blocks by first coordinate. The two changes create supports intersecting at one point, which will produce a 3-cycle.

# 14  Transverse signs and a commutator

Before modification, at a fixed input the seven output blocks translate and each block uses an even column of the seed. At fixed output the preimages order the seven blocks by a constant minus h. Block size eight makes this block permutation even, while the seven inner symbol maps give odd sign.

The first change cycles just three row indices in each affected column and each affected fixed-symbol reading. The second affects inputs with first coordinate zero and outputs with first coordinate six, again cycling just three rows. Both transverse families remain permutations of unchanged sign.

## An element moving just three points

Let R(h,i) denote the modified rows and apply products right to left. Write T=R(4,0)² for unit translation of the first coordinate. Set

```
a = R(1,0) T⁻¹                      b = T R(6,0).
```

The map a adds one to x only for y=0. The map b applies Q₁ to y only for x=0. The supports meet only at (0,0). Their commutator is a 3-cycle.

```
aba⁻¹b⁻¹ = ((0,0)  (1,0)  (0,1))
```

A pointwise check needs no inverse arrays. With c denoting the displayed 3-cycle, the identity to test is

```
ab = cba.
```

# 15  Why the rows generate the alternating group

Conjugate the last 3-cycle by R(0,i) and then by powers of T. Since Qᵢ(0)=i and Qᵢ(1)=Q₁(i), the following triples occur as supports for every x and i.

```
{(x,i), (x+1,i), (x,Q₁(i))}
```

These connect all seven points at each fixed i and link the second coordinates within each of the two cycles of Q₁. Conjugate the triple at i=3 and x=0 again by R(0,3). The map Q₃ sends 3 and 4 to 1 and 7, bridging the components.

## Lemma on connected triples

A connected family of supports of 3-cycles generates the alternating group on its union. Start with one triple and add intersecting triples. If just one point is new, the old alternating group is transitive on unordered pairs. Taking inverses as needed gives every 3-cycle through the new point and two old points.

If p,q are new, conjugate (u p q) by the old group to get (v p q) at a different old vertex v. The product of the former with the inverse of the latter involves only one new point. Now add the new points separately. All 3-cycles generate the alternating group since products of two transpositions split into 3-cycles.

Every row is even, so the row group is exactly A₅₆. This example combines full alternating generation with every single-table test of Section 12.

# 16  Proof scope and remaining tests

## Missing compatibility between tables

At one root, the squares for different branch pairs must arise from the same family of branch matchings. After changing roots they must still read the same host edges. Section 13 supplies central data for one pair. It leaves the 3080 separated choices and other pairs and roots unspecified. The example does not establish global realization of zero.

## Verification record

P854.lean contains 44 theorems checked with Lean 4.19.0. Starting from the incidence and signing conditions in the text, it performs the numerical reduction, evaluates eleven sixth traces in the kernel, and checks the weight deductions, seed, absence of fixed points of the 55 squared nonidentity rows and commutator action.

Deriving the counts from adjacency, Latin parity, the passage from full matrices to small blocks, chord completeness and the generation lemma remain written arguments. A separate program expands the power difference by cyclic marks, enumerates all chord subsets and tests the full order-56 table in all three directions.

## Earlier studies

Studies 352, revised 621 and 638 supply the identities in Section 2. Studies 401, 406, 442, 446 and 853 give the grid, pentagon, hexagon, earlier local model and weight budgets. Versions are pinned at repository commit b19856f18065.
