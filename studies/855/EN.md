# Transport matchings under seven labels

*An independent set at degree four and a 128-pair bound*

Zijia Zhang  ·  2026-12-30  ·  Working paper, not peer reviewed

Research, writing and formalization assisted by ChatGPT.

Suppose a simple strongly regular graph has parameters (3250,57,0,1). A directed edge zt defines a grid with 56 rows and 56 columns. Each pair of different rows carries a perfect matching. Give the columns residues modulo seven, eight columns per residue, using the same labelling for every row. Call a matching mixed when its label increment depends on the input column.

## Main theorem

Let G have the rows as vertices and the mixed matchings as edges. For every directed edge and every such labelling, G has minimum degree at least four, its degree-four vertices form an independent set, and

```
|E(G)| ≥ 128.             |V(G)| = 56.
```

Equality forces 24 vertices of degree four and 32 of degree five. Each of the latter has three neighbours of degree four. Together the degree-five vertices induce even cycles, each balanced between the two types of Section 14. Attainment is open.

## Why several tables matter

One table consists of all matchings out of one row, including the identity. We construct a table meeting three sign tests, generating the alternating group and differing from translations in 168 cells. Actual two-step routes rule it out. The theorem assumes neither even transports nor zero Petersen copies.

# 1  Fifty-six tables at a base edge

The parameters specify 3250 vertices of degree 57. Adjacent vertices have no common neighbour, and distinct nonadjacent vertices have exactly one. In particular there are no triangles or quadrangles. Following Study 401, write

```
I = N(z) ∖ {t},       X = N(t) ∖ {z}.
```

For i in I and a in X the edge ia would create a quadrangle. Write (i,a) for their common neighbour. It lies outside the two endpoints and their neighbourhoods. A cell determines both its coordinates, since two neighbours on one side would give a quadrangle.

```
2 + 2 × 56 + 56² = 3250.
```

Cells in one row or column are nonadjacent. The remaining 55 neighbours of each cell are cells, at most one in each other row and at most one in each other column. Both bounds must be attained everywhere.

## Two tables share inverse permutations

```
(i,a) ~ (j,Pij(a))      (i ≠ j),     Pji = Pij⁻¹,     Pii = id.
```

For fixed i this gives a Latin square Tᵢ with rows j, columns a and symbols Pij(a). At fixed input, the outputs range over X. At fixed output, the preimages do as well. The identity Pii is added by convention.

At root z with base branch t, start at a on the matching circuit t,i,j,t. Its intermediate cells are (i,a) and (j,Pij(a)), ending at Pij(a). Thus these permutations are the transports of Study 401.

# 2  Direct and indirect routes

Look from (j,a) towards another row i. Column a of row i already shares the column vertex with the starting cell. Of the other 55 cells one is adjacent and each of the remaining 54 has a two-step route through a cell. An intermediate row is different from i and j.

Each intermediate row k gives one such route. A collision with the direct route makes a triangle, and a collision of two indirect routes makes a quadrangle. With k=i standing for the direct route we obtain a multiset identity.

```
{ Pki(Pjk(a)) : k ≠ j } = X ∖ {a}.                      (1)
```

Including k=j counts the direct route a second time. This extra term matters in the congruence below. The same counting also takes a matrix form. Let H be adjacency on the whole grid, U and K the cell-to-row and cell-to-column incidence matrices, and J the all-ones matrix.

```
H² + H = 56I + J − UUᵀ − KKᵀ.                          (2)
```

Both diagonals are 55. A pair sharing a row or column has its common neighbour outside the grid. Every other distinct pair contributes once by adjacency or a common grid neighbour. Study 481 uses a related matrix with one row removed. Here all 3136 cells are retained.

# 3  Displacements and the residual multiset

Fix a balanced map b from X to residues modulo seven. The following displacements are taken modulo seven. A constant displacement defines a pure matching of shift hij. Inversion negates displacements and reorders inputs, so mixing is independent of orientation.

```
dij(a) = b(Pij(a)) − b(a),      Dᵢ = { j : dij is nonconstant }.
d = |Dᵢ|,                     G has neighbour set Dᵢ at i.
```

Fix i for now. At every a the 56 values dik(a) use each residue eight times. Delete the constant shifts, including hii=0. The same multiset Rᵢ of size d remains. Fixing the output gives the same conclusion.

```
{ dik(a) : k ∈ Dᵢ } = { −dki(a) : k ∈ Dᵢ } = Rᵢ.
```

Write S for the sum of the entries of Rᵢ. From (j,a) with j different from i, read the reverse displacement on the second step indexed by k.

```
vₖ(a) = −dki(Pjk(a)),       Σ(k ∈ Dᵢ) vₖ(a) = S − dji(a).    (3)
```

To prove (3), add k=j to (1) and split the total displacement into two steps. The first steps sum to zero, the second to dji(a). After negation the pure terms sum to −S. When j is mixed, removing vⱼ(a)=−dji(a) leaves sum S.

Zero total uses the fact that eight copies of all seven residues sum to zero modulo seven. For smaller analogues with total C, both the first steps and the routes before duplication sum to C. The pure terms sum to C−S, so subtract C on the right of (3).

# 4  From residues to squared norms

If d vanishes, (3) forces all shifts to vanish, contradicting balance. Assume d positive. Choose any nonzero multiplier u and any c. Write f(r) for the representative of ur+c between zero and six. Take the mean and the unnormalised variance over Rᵢ with multiplicities.

```
μ = (Σ f(r))/d,        V = Σ (f(r) − μ)²,        r ∈ Rᵢ.
```

Define x on cells (k,a) by f(−dki(a))−μ on mixed rows k and zero elsewhere. Every column sums to zero. Its squared norm is 56V. By (2) and symmetry of H,

```
‖2Hx + x‖² = 225‖x‖² − 4‖Uᵀx‖² − 4‖Kᵀx‖².
```

The factor 225 is 4×56+1. The cross term combines with H² to give the left side of (2), and the J term vanishes by zero total. Fix a pure row j different from i, where x vanishes. Set

```
Z(a) = (Hx)(j,a) = Σ(k ∈ Dᵢ) f(vₖ(a)) − Σ(r ∈ Rᵢ) f(r).
```

This is an integer congruent to u hij. Each Pjk is a bijection, so the 56 values of Z sum to zero. We have made no assumption that the mixed matchings individually have the same distribution.

# 5  Classifying the short multisets

For Z congruent to r with 0≤r≤6 the product (Z−r)(Z−r+7) is nonnegative. Summing over 56 entries of sum zero gives a sum of squares at least 56r(7−r). Let C sum r(7−r) over pure rows with r the least nonnegative representative of u hij. The identity contributes zero.

```
448 − 12d ≤ C ≤ 225V/4.                                  (4)
```

The seven costs sum to 56 and their maximum is 12, giving the lower bound. Keeping only the pure-row terms 4Z² gives the upper bound. If d≤4 then C≥400, so every affine lift must satisfy V>5.

## A reproducible finite check

A constant multiset has V=0. Otherwise first normalise two distinct values to 0 and 1 by an affine map. Run through the seven choices at each of at most two remaining positions, and all 42 lifts. The comparison uses the integer D=dV.

```
D = d Σ f(r)² − (Σ f(r))²,            R = {0,1,2,4}.
```

For lengths two and three the minimum D is at most 1 and 14 respectively. Of 210 multisets of size four, 196 have minimum D at most 20. The remaining 14 are exactly c+R or c−R, of minimum D equal to 35. We used 2R=4R=R. In particular the minimum degree is at least four.

# 6  Three readings remove translations

Let d=4 and write Rᵢ=c+εR with ε a sign. For each j in Dᵢ delete its own term in (3). The other three readings sum to S=4c. Replacing each v by ε(v−c) gives three entries in R summing to εc.

Pool all 56 inputs for the four choices of j. Each k contributes the distribution of dik once for each of three j. Since Rᵢ has no repeated entry, each of the four normalised residues occurs 168 times in this pool.

If εc is nonzero, multiplication by 1, 2 or 4 takes it to 1 or 3 while preserving R. Write an unordered triple as three digits. Weights are in the order 0,1,2,4.

```
1       001, 044, 224          (4, −8, 1, −2)
3       012, 111, 244          (−2, 0, 2, −1)
```

Each line lists every admissible triple. Each triple has weight zero. The pooled weight would be −840 or −168, a contradiction. Thus c=0. After negating the negative type, the only triples of sum zero are

```
000                 124.                                  (5)
```

# 7  Four equal parts in each matching

At a degree-four vertex i negate all labels if necessary so that Rᵢ=R. Write tₖ(r) for the number of inputs with dik equal to r. For every r in R the sum over the four k equals 56.

Take different k,l in Dᵢ and choose a third member j. By (5), for each input vₖ and vₗ vanish together or neither vanishes. Both readings merely reorder inputs. Hence tₖ(0)=tₗ(0), and each count is 14.

Fix j again. Among the three readings with the self term removed, the three nonzero residues occur equally often. Their respective totals are 56−tⱼ(r). The matching has 56 inputs, so

```
tⱼ(0) = tⱼ(1) = tⱼ(2) = tⱼ(4) = 14.                      (6)
```

## Consequences for approximate translation

Choose a predicted constant separately for each matching. Each mixed matching at a degree-four vertex costs at least 42 errors, attained by a value in its support. Assigning the four entries of Rᵢ bijectively also respects the global prediction quotas. The minimum total is exactly 168.

This figure applies only at degree four. For larger mixed degrees this argument does not raise the general 97-cell bound of Study 495 to 168.

# 8  Seven readings at adjacent low vertices

Call a degree-four vertex low. Suppose i and j are both low with a mixed matching between them. By inversion and (6) take Rᵢ=R and Rⱼ=−R. Let m be the size of the intersection of their mixed neighbourhoods, between zero and three.

Now travel from (i,a) towards row j. Write x₀=dij(a). Order the other three mixed increments out of i as x₁,x₂,x₃, placing exclusive intermediates first and common ones last. For the three intermediates l at j write y=dlj(Pil(a)). Order them as y₀,y₁,y₂ by the same rule, aligning the common part by row.

The four x entries permute R. The three y entries follow by applying (5) at j with i omitted and negating back to R. Each position uses each value 14 times. There are at most 24×7=168 possible words per input.

## The multiset of route increments

Let A list the pure shifts hkj for intermediates k exclusive to i, and B the pure shifts hil for intermediates l exclusive to j. Both lists have length 3−m. Remove the pure-pure routes and denote the remaining multiset of increments by W.

Put n=3−m and index A and B from zero. The direct term is x₀. Each exclusive intermediate contributes one term. At a common intermediate add the two displacements along the same route. All entries are modulo seven.

```
W = {x₀} ⊎ {x[k+1]+A[k], y[k]+B[k] : 0 ≤ k < n}
          ⊎ {x[k+1]+y[k] : n ≤ k < 3}.
```

# 9  A fixed distribution for every input

Reading (1) from i towards j gives seven zero and eight of each nonzero increment, since only the input column is omitted. Pure-pure routes contribute a fixed multiset. Thus W is the same for every a. Swapping the ends and negating b reverses every route by inversion. Its distribution over all inputs is preserved, so the constant W is unchanged and A,B exchange roles.

```
|W| = 7−m,       Σ W = Σ A + Σ B   (mod 7).
```

The sum identity follows because x and y each sum to zero. The direct term requires W to contain R. Every singly shifted term requires its translate of R. Let n(t) count positions s in (0,A,B) with t in s+R. By (6),

```
4 mult_W(t) ≥ n(t).                                    (7)
```

For m=0 no path is mixed on both sides, so (7) is exact. Then n(t) is at most seven, forcing each residue to occur once in W. The shifts must also occur once each. Indeed R meets every nontrivial translate in two entries. If shift s occurs e times, summing n(t) on s+R gives

```
4e + 2(7−e) = 16,       e = 1.
```

# 10  Reducing the four overlap sizes

At overlap zero, A and B partition the nonzero residues into triples. Allow exchanging the ends and multiplying all entries by 2 or 4. The twenty ordered choices have representatives A equal to 123, 356, 125 and 126, with B complementary. Read strings digit by digit in the indicated order.

## One common intermediate

W has six entries. If the four shifts in A,B all vanish, (7) requires each value of R at least twice. A nonzero translate together with R already covers six different values. The omitted value belongs to 3,5,6 and can be scaled to 6 by 1, 2 or 4.

The allowed shifts are 0,1,3. Let their counts in A,B together be z,o,t. The sum of W is one modulo seven. Applying (7) at residue 1 gives the third constraint.

```
z+o+t=4,     o+3t ≡ 1 (mod 7),     1+z+o ≤ 4.
```

Hence z=0 and o=t=2. Only 11 versus 33 or 13 versus 13 remains.

## Two or three common intermediates

For m=2 the five entries of W cannot accommodate a nonzero translate. A and B each contain only zero. The sum forces the extra entry to be zero as well. For m=3 we simply have W=R.

# 11  Eight pointwise tests

Brackets such as [x₁=0] denote indicators. The following are necessary conditions. On each line run over 24 permutations x and seven choices of y, retaining precisely those words whose output in Section 8 equals W.

```
m=0, W=0123456
A=123, B=456       [x₀=0] + [x₀=1] + [x₁=0] ≥ 1
A=356, B=124       [x₀=0] ≥ 1
A=125, B=346       [x₂=0] ≥ 1
A=126, B=345       [x₀=0] + [x₀=2] + [x₀=4] ≥ 1
m=1, W=012345
A=11, B=33          [y₀=0] = 0
A=13, B=13          [x₂=0] + [y₀=4] ≤ [y₂=2]
m=2, W=00124      [y₀=0] ≥ 1
m=3, W=0124        [x₀=0] + [y₀=0] ≥ 1
```

For example with 11 versus 33, y₀ zero forces all y entries to be zero and repeats the shift 3. With 13 versus 13 the six terms are

```
x₀, x₁+1, x₂+3, y₀+1, y₁+3, x₃+y₂.
```

Exactly 16 words pass this permutation test. Checking them gives the stated inequality. Summation over 56 inputs would give 28≤14. Every other line also contradicts a total of 14 for each indicator. Thus the low vertices of G form an independent set.

# 12  Capacity for low neighbours

Call all other vertices high. Fix a high vertex k of degree d≥5 and let l count its low neighbours. Viewed from k, each matching to a low neighbour uses four residues 14 times each, on R or −R. If a residue occupies w slots of Rₖ, its total capacity over all inputs is 56w.

If at least five low neighbours use just one support, its four values each require at least 70 occurrences, hence two slots each and d≥8. If both supports occur, all seven residues require slots. Five or more low neighbours force a second zero slot, again giving d≥8.

## An additional restriction at degree five

If d=5 and there are four low neighbours, they must use the same support. These four matchings together consume exactly 56 occurrences of each support value. Removing four full slots leaves one slot for the fifth matching. This would make it pure, contradicting membership in G.

```
d = 5             l ≤ 3
d = 6,7          l ≤ 4
d ≥ 8             l ≤ d
```

All three rows give the following linear inequality at each high vertex.

```
16 + 3l ≤ 5d.                                             (8)
```

# 13  The bound and the equality case

Let L count the low vertices and T be the sum of degrees in G. Minimum degree and the definition of low give T at least 280−L. Independence means the sum of l on high vertices equals 4L. Summing (8) over high vertices gives

```
5(T−4L) ≥ 16(56−L) + 12L,
T ≥ max(280−L, (896+16L)/5) ≥ 256.
```

The lines intersect at L=24. Thus at least 128 unordered pairs are mixed. At equality the 32 high vertices all have degree five with 96 edges to low vertices. Every high vertex must meet its cap of three low neighbours. The induced graph on high vertices is simple and 2-regular.

## Across choices of the base edge

Choose balanced labels independently at every directed edge. For fixed z run t through its neighbours. Mark the triple {t,i,j} in this neighbourhood when ij is mixed in the corresponding G. A triple is marked at most three times, so at least 2432 distinct triples are marked per z.

```
57 × 128 / 3 = 2432,          3250 × 2432 = 7,904,000.
```

These triples have a unique common neighbour z. They differ from the separated triples used in Study 854 for parity counts. Mixing depends on the labels and does not imply positive odd transport count.

# 14  Each cycle splits evenly at equality

Assume equality. The three matchings from a high vertex k to low vertices have one common support S, either R or −R. Otherwise at least seven slots are needed. Write Rₖ as S with one extra entry s, and call S the type of k. After subtracting 14 per support value for each low neighbour, the two cycle edges at k have aggregate counts

```
C(r) = 14 [r ∈ S] + 56 [r=s].
```

## Adjacent extra entries are negatives

For the neighbouring high vertex use T,t and D. On the shared edge, the count of r from k is at most M(r)=min(C(r),D(−r)). Its other edge is mixed and uses any one value at most 55 times. We need all three inequalities

```
Σ M(r) ≥ 56,       C(s) ≤ 55+M(s),       D(t) ≤ 55+M(−t).
```

If s belongs to S then M(s) is at least 15, forcing t=−s. If s is outside S and t≠−s, we still need −s in T, hence T=S. Only zero, s and −t can contribute, each at most 14, contradicting the first inequality.

All extras on one cycle now lie in a single pair ±s. Pick r in 1,2,4 avoiding that pair. Each positive vertex contributes 14 occurrences of r and each negative vertex 14 of −r. Reversal pairs the totals. Thus each cycle is even, with equal numbers of the two types. There are 16 high vertices of each type. Counting the edges to low vertices gives 12 low vertices of each type.

# 15  A table beyond the 97-cell test

In its original seven labels, the example of Study 854 has just 21 increments differing from the designated constants. Study 495 already rules out its completion. For a stronger test use the same seed of order eight, with images in zero-based order.

```
Q₀   01234567      Q₁   12045673      Q₂   20156734      Q₃   34617250
Q₄   45701326      Q₅   56370142      Q₆   67423015      Q₇   73562401
```

Rows are (h,i), inputs (x,y), with first coordinates modulo seven and second coordinates from zero to seven. The default output is (x+h,Qᵢ(y)). Let B=(1,2,3,5) be an ordered list indexed from zero. Make two changes.

When i=0 and h=Bₐ, replace the shift by the entry of B indexed by the bitwise exclusive-or of a and the residue of y modulo four. When h=6, x=0 and i<3, replace the index of Q by i+1 modulo three.

```
B = 1+R,             4 × (56−14) = 168.
```

Each altered horizontal row uses B uniformly and every other row has constant shift. Even free rowwise prediction costs 168 errors. The table passes (4) since the minimum V is 35/4, yet B is a nonzero translate, excluded from real grids by Section 6.

# 16  Signs, short cycles and generation

The seed has even rows and columns and odd row-to-column readings at each fixed symbol. After expansion a fixed input gives seven even within-block readings, and a fixed output gives seven odd ones. Permuting blocks of size eight is even. In either transverse reading the horizontal trade acts by identity or two transpositions and the vertical one by identity or a three-cycle on row indices.

Rows stay even by translations on seven points at each y or replacement by an even seed row within a block. In changed rows the first coordinate advances by a constant nonzero step, globally or at fixed y. Other nonidentity rows exclude cycles of length one or two by their step or the seed.

## Isolating a seven-cycle

Write M(h,i) for a row. Set Uᵢ=M(0,i) and T=M(4,0)². Compose from right to left. The conjugated translations in this product commute.

```
c = (2,4,3,5,0,5,2,1),        a = ∏ᵢ (Uᵢ M(1,0) Uᵢ⁻¹)^(cᵢ).
b = T M(6,0),         aba⁻¹b⁻¹ = ((0,0) (1,0) (0,1)).
```

Summing at each y gives steps (1,0,0,0,0,0,0,0) for a. Only at x=0 does b apply Q₁. The supports meet just at the origin. Section 17 explains why this three-cycle suffices.

# 17  Generation and verification scope

Conjugate the commutator first by Uᵢ and then by powers of T. Since Qᵢ(0)=i and Qᵢ(1)=Q₁(i), the resulting triples have supports

```
{(x,i), (x+1,i), (x,Q₁(i))}.
```

These triples give two connected components according to the two cycles of Q₁. Conjugating the support for x=0 and i=3 by U₃ connects them, since Q₃(3)=1 and Q₃(4)=7.

Three-cycles with connected supports generate the alternating group. Start with one triple and add intersecting supports. For one new point, transitivity of the old alternating group on unordered pairs and inversion supply all required three-cycles. For two new points p,q, conjugate (u p q) to (v p q) for different old u,v. Multiplying the first by the inverse of the second adds just one new point, then add the other. All rows are even, giving precisely A₅₆.

## Proof boundary

The 68 theorems in Lean 4.19.0 check the energy estimate, finite classifications, eight rejection certificates, degree sums and key operations on the example. The separate program enumerates 18 configurations and checks the full table. Grid construction, deriving certificate inputs from matchings and the generation lemma use written proofs.

Zero Petersen copies and the existence question for degree 57 remain unresolved by this work.
