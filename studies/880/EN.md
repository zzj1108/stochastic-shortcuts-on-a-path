# Giant flip components and far-pair colours

*Study 880   ·   The cost of missing support edges*

Zijia Zhang  ·  2027-01-01  ·  Working paper, not peer reviewed

Research, writing and formalization assisted by ChatGPT.

Assume a Moore graph of degree 57 and diameter two. Group its hexagons by connectivity under flips. If at most one million hexagons lie outside one component, the component uses every vertex and misses at most two host edges.

## A conditional positive lower bound

In this regime, a single missing edge lies in at least 2,492 Petersen copies. Two missing edges forming a far pair force at least 17,434 copies in the graph. The proof uses three successive flips and counts overlaps among copies.

For arbitrary families we bound the variance of colour proportions. If ten thousand internal edges are missing and at most ten of them meet any vertex, more than half of all hexagons lie outside the family.

We have no proof that an omission must occur. Section 28 specifies the formal scope.

# 02   Hexagons and flips

The host has 3,250 vertices and no triangles or quadrangles. Distinct nonadjacent vertices have a unique common neighbour μ. We follow Study 872, Sections 2–4 and 10, and Study 873, Sections 2–4.

Index the core points cᵢ of an unoriented hexagon modulo six. Add three tips aᵢ, indexed modulo three. The induced nine-set is a state with six core edges and six legs joining the tips to the core. Girth excludes all other edges.

```
aᵢ = μ(cᵢ, cᵢ₊₃)       bᵢ = μ(aᵢ₊₁, aᵢ₊₂)
```

A flip removes aᵢ and inserts bᵢ. The new tips are cᵢ, cᵢ₊₃ and bᵢ. Flips are reversible and the flip graph is cubic. Adjacent removed and inserted points complete a Petersen graph. The ten possible deletions form a single closed component of ten states.

All other components are open. Each component order is divisible by ten. P counts Petersen copies by vertex set.

Joining a new point to all tips gives Petersen. An insertion meeting the removed tip does exactly this. Label each deletion by the omitted vertex. Its three flips move the label to its three neighbours in the copy, so no flip leaves these ten states.

# 03   A far pair has a unique colour

Two edges are far if they induce just two edges on four endpoints. The two cross pairings use unique two-step paths. They give exactly two hexagons with these opposite edges. Solid and dashed connections below show the alternatives.

In either pairing, both midpoints of the alternative are tips. Flipping the third tip exchanges the pairings, so their component is a well-defined colour.

Removing both closed neighbourhoods leaves 56² vertices of internal degree 55. Write B for the edge count, D for the far partners per edge and T for the hexagon count. Each hexagon has three opposite pairs.

```
B = 92,625     D = 56² × 55 / 2 = 86,240
3T = BD        T = 2,662,660,000
```

# 04   Three equal edge totals

Select a family K of whole components with N states. Its support is the union of their vertices and edges. Write w(e) for the number of far partners of e in these colours. For fixed e record its core and leg indicators C and L in Q and the number Z of its appearances among the edges added by the three possible flips out of Q.

A core edge stays core once and becomes a leg twice. A leg disappears once and becomes core twice. Summing over neighbours R of Q gives

```
Σ C(R) = C(Q) + 2L(Q)      Σ L(R) = 2C(Q) + Z(Q)
```

Sum again over Q. Each left side counts every term three times. Each far partner contributes two core states, giving

```
Σ C = Σ L = Σ Z = 2w(e)       Σₑ w(e) = 3N
```

Thus positive weight characterizes support membership. These identities include closed components.

In particular Z may count repeats. At a closed state the three insertions coincide. The next packing bound needs openness.

# 05   The first twelve points

Through Section 9 take only open components. At a fixed start Q all three insertions bᵢ are outside the nine-set since no two tips share a neighbour there. Coincident insertions would meet all three tips and close the component.

Two different b points share a tip and cannot be adjacent. An edge from bᵢ to aᵢ would close the state. An edge to a core point joined to either retained tip makes a triangle. An edge to cᵢ or cᵢ₊₃ makes a quadrangle through a neighbouring core point and a tip.

Thus these twelve points induce exactly three classes of six edges each, all supported.

```
cᵢ cᵢ₊₁        cᵢ aᵢ        aⱼ bᵢ  (j ≠ i mod 3)
```

The three tips and the three b points form a second hexagon. The local formal proof starts with these twelve points and their induced adjacencies.

# 06   Six distinct second insertions

Remove aᵢ and then cᵢ₊₃. As i runs modulo six this gives all six two-step walks without immediate reversal. The second insertion pᵢ and the resulting tips are

```
pᵢ = μ(cᵢ, bᵢ)        tips = {pᵢ, cᵢ₋₂, cᵢ₊₂}
```

The pair cᵢ and bᵢ has no common neighbour in the first twelve. These two are the only contacts of pᵢ there. Every other core point is within two steps of cᵢ, using a tip for its opposite. Each other b is two steps from bᵢ. Every tip meets cᵢ or bᵢ. Another contact would make a triangle or quadrangle.

Thus the six p points have distinct unique core neighbours. We have obtained 30 supported edges on eighteen vertices.

```
6 + 6 + 6 + 12 = 30
```

For example, remove a₀ and then c₃. In the intermediate state the neighbours of c₃ are c₂ and c₄. These become tips together with p₀.

# 07   The third step forces every chord

The points pᵢ and pᵢ₊₃ share bᵢ. Consecutive p points have a three-edge path through the core. Neither pair can be adjacent. Possible extra edges are chords from pᵢ to pᵢ±₂.

The third flip retains pᵢ and cⱼ and removes the other tip. Of its two added edges record only the one starting at pᵢ. The dashed line below is a hypothetical chord.

```
j = i ± 2       t(i,j) = μ(pᵢ,cⱼ)       pᵢ → t(i,j)
```

If the chord exists, pⱼ is this common neighbour. The reverse applies too. Every host edge inside the eighteen points is therefore supported, with both orientations recorded for each chord.

# 08   Half weights and the edge bound

A third-step head lies outside the first twelve since the only possible contacts of pᵢ there, cᵢ and bᵢ, both miss cⱼ. The two heads from pᵢ differ since cᵢ₋₂ and cᵢ₊₂ already share cᵢ₊₃. Thus the twelve directed records differ and avoid the 30 earlier edges. Give each record half weight and each earlier edge one. No edge receives more than one per start Q.

Sum over starts. Each final flip has two nonreturning predecessors, giving 2ΣZ second-step hits. At step three fix a final flip and added edge xy with x new and y retained. Exactly one predecessor inserted y, namely the reverse of deleting y. It has two predecessors. Thus the selected third-step edges also give 2ΣZ hits.

```
2w + 2w + 2w + 4w + (4w)/2 = 12w ≤ N
```

It matters that only one of the two added edges is recorded at step three. The multiplicity argument uses the endpoint that was new on the preceding flip.

# 09   When endpoints cannot coexist

Let Sₓ sum the weights on edges incident with x. Counting ends of core edges gives Sₓ core appearances of x. On legs a core point contributes one and a tip contributes two, so x appears as a tip Sₓ/2 times.

Reversal equates first insertions with tip appearances. Second insertions count twice as often. Distinctness of the eighteen points gives the following number of starts whose set contains x.

```
Sₓ + Sₓ/2 + Sₓ/2 + Sₓ = 3Sₓ ≤ N
```

For any host edge xz every start containing both endpoints pays a full unit, including the two halves for a chord. Inclusion and exclusion gives

```
3(Sₓ + S_z) ≤ N + 12w(xz)
```

For an omitted edge the two sets of starts are disjoint, even when both endpoints belong to the support.

For example, any host edge joining two vertices each satisfying 6S greater than N must belong to the support.

# 10   Applying the bounds outside the family

Keep K open and write δ = T − N. Let Pₑ and Pₓ count copies through a specified edge and vertex. A Petersen copy has four core states on each of its edges, hence contributes weight two there and vertex sum six at each of its vertices.

Remove all closed components from the complement. This leaves δ − 10P open states. Total edge and vertex weights are D and 57D. Applying Sections 8 and 9 to the remainder yields

```
12(D − w(e) − 2Pₑ) ≤ δ − 10P
3(57D − Sₓ − 6Pₓ) ≤ δ − 10P
```

Rearrangement gives two local constraints. Removing copies changes both the loads and the available states.

```
1,034,880 + 10P ≤ δ + 12w(e) + 24Pₑ
14,747,040 + 10P ≤ δ + 3Sₓ + 18Pₓ
```

One can count the four core states directly. The deleted point must avoid both closed endpoint neighbourhoods, leaving four choices in the copy.

# 11   Three tests for a large component

A missing vertex x costs at least 8,192,800 outside states by Pₓ ≤ P and 10P ≤ δ. If P vanishes, a missing vertex costs at least 14,747,040 states and a missing edge at least 1,034,880.

When δ is at most one million, a single component this large is automatically open. With P zero, every edge and every vertex must satisfy

```
w(e) ≥ 2,907        Sₓ ≥ 4,582,347
```

More generally let x have support degree d. For each supported base edge at x at most d−1 other rows are active, with just 56 matching edges per row pair. Sum over the d base edges to obtain

```
Sₓ ≤ 28d(d−1)(d−2)
δ + 84d(d−1)(d−2) + 8P ≥ 14,747,040
```

# 12   Three edge-pair counts

Use all states now. Let C and L be the core and leg indicator matrices with states as rows and host edges as columns. Ordered edge pairs have type 0 for equality, 1 for incidence, 2 for disjoint edges with a cross edge and 3 for far pairs. In type 2 the cross edge is unique by girth.

```
type       CᵀC       CᵀL       LᵀL
  0     172480         0    172480
  1       3080      3080      1540
  2         55       110        55
  3          2         0         4
```

Each entry is exact for a specified pair, without averaging over its type. Section 4 gives the diagonal. The next three sections prove the remaining entries.

Each edge has respectively 1, 112, 6,272 and 86,240 partners in these classes. Each column sums to 12D with these multiplicities.

# 13   Two core edges

Fix distinct nonadjacent vertices u and v. After excluding their common neighbour each has 56 neighbours left. For any y on the u side, the unique common neighbour of y and v lies on the v side and differs from the excluded point by triangle avoidance. Reversal gives a perfect matching.

Thus exactly 56 three-edge paths join u to v. Any two have disjoint interiors and form a hexagon. Each specified three-edge path has 55 completions.

Two incident core edges extend at one fixed end in 56 ways. For a type 2 pair the cross edge is compulsory since the core is induced, so the three-edge path is fixed. Section 3 handles far pairs.

```
56 × 55 = 3,080        55        2
```

There is no extra factor of two for orientation. Once the three-edge path is fixed, the remaining three edges determine a unique complementary path.

# 14   One core edge and one leg

For core xy and leg xz, x is core and z is a tip. Choose the opposite v of x among the 56 other neighbours of z. The matching fixes the path from x through y to v, leaving 55 choices for the second path.

For type 2 write a−b−c−d with core ab and leg cd. If c is a tip, b and d are opposite and the path through a is fixed. If d is a tip, the opposite of c is μ(a,d), with path from c via b and a fixed. Each case gives 55 completions, all recovering the required leg.

The core end of any leg, its two core neighbours and its opposite cover all six core edges. Thus a far pair contributes zero.

```
3,080         55 + 55 = 110         0
```

In the second case one more core step after c, b, a reaches the opposite of c. It meets both a and d. This is where uniqueness is used.

# 15   Two legs

A shared endpoint must be a tip since a core point has only one leg. The other ends are opposite. Choosing two of 56 paths gives 1,540 states.

For disjoint legs the core ends cannot be opposite, as that would give a common tip. Neither tip can meet the other core end. A cross edge must therefore join the core ends. Flipping the third tip makes both legs core. Its unique inverse demotes the outer ends of the three-edge path, giving 55.

For far legs the core ends are two steps apart on the hexagon. Again flip the third tip. Conversely from opposite core edges there are two choices of which opposite endpoints to demote. The resulting tips identify the choice and the third tip recovers the original state.

```
56 × 55 / 2 = 1,540       55       2 × 2 = 4
```

# 16   How many copies can two edges share?

Let P(e,f) count copies containing two distinct edges. Every copy is induced since its internal distances are at most two. Different copies give disjoint sets of closed states.

In a copy the neighbours of the deleted vertex become tips. For incident edges delete the third neighbour of the common end to make both legs. For outer edges of a three-edge path delete the common neighbour of the outer endpoints. For far edges delete the common neighbour of any cross pair of endpoints. The four choices are distinct by triangle avoidance.

Each copy thus uses at least 1, 1 or 4 two-leg states for these types. Divide the available counts by those costs.

```
type                 1          2          3
LᵀL               1540         55          4
P(e,f) ≤          1540         55          1
```

# 17   One or two missing edges

Take one or more open components with δ ≤ 1,000,000. For any omitted edge e, Section 10 and Pₑ ≤ P give

```
34,880 + 10P ≤ 24Pₑ
34,880 ≤ 14Pₑ        P ≥ Pₑ ≥ 2,492
```

Now suppose both e and f are missing. Let l be the corresponding cap in Section 16. At most P copies contain at least one edge, with at most l counted twice.

```
69,760 + 20P ≤ 24(Pₑ + P_f) ≤ 24(P + l)
P ≥ 17,440 − 6l
```

The three relative positions give the following lower bounds on the total number of copies.

```
type              1           2           3
P ≥           8,200      17,110      17,434
```

Section 11 rules out missing vertices here. All omissions are internal.

# 18   Three edges eliminate the unknown total

Mark any three distinct host edges. Let s sum the three Pₑ, let b sum P(e,f) over the three unordered pairs and let W sum the three weights in K. A copy containing k marked edges satisfies

```
4k ≤ 5 + 3k(k−1)/2      (k = 0,1,2,3)
4s ≤ 5P + 3b
```

Add the three edge inequalities of Section 10. The term 24s is at most 30P + 18b, cancelling exactly the 30P on the left. No value of P is presumed.

```
1,034,880 ≤ δ + 4W + 6b
b ≤ 4,620       δ + 4W ≥ 1,007,160
```

If δ is at most one million then every three weights sum to at least 1,790. The third smallest weight is at least 597. At most two edges can be missing. For three pairwise far edges one may use b ≤ 3 directly.

# 19   Combining the two incidence matrices

From now on K may include closed components. Put Y = 3C + 8L. Each state has six core edges and six legs. By Section 4 the two matrices have equal column sums within every component. Let χ indicate the states of K and let w be its vector of edge weights.

```
Y 1 = 66 · 1        Yᵀ 1 = 22D · 1        Yᵀ χ = 22w
```

The four entries of YᵀY follow from Section 12.

```
YᵀY = 9CᵀC + 48CᵀL + 64LᵀL
12,591,040       274,120       9,295       274
```

The ratio has a computational motivation. On the 64-eigenspace of X below, substituting Section 12 in the Gram matrix of αC + (1−α)L gives the eigenvalue below. This suggests α = 3/11. The proof needs no optimality assertion.

```
268,380 + 211,750 (α − 3/11)²
```

More explicitly, the three columns in Section 12 act there by the scalars 380,380, 226,380 and 284,130.

# 20   Reduction to two squared norms

Let M be the unsigned vertex-edge incidence matrix, A the host adjacency matrix, X = MᵀM, J the all-ones matrix and Id the identity. Counting two-step paths gives

```
MMᵀ = 57 Id + A       A² = 56 Id − A + J
X² = 57X + MᵀAM
```

The entries of X are 2, 1, 0, 0. Those of MᵀAM count ordered adjacencies between endpoints and are 2, 2, 1, 0. Comparing with Section 19 gives

```
YᵀY = 12,061,116 Id − 258,393 X + 9,021 X² + 274 J
```

Take a real edge vector u of sum zero. Then v = Mu also sums to zero. Let U and R be their squared norms and H the adjacency form on v.

```
U = uᵀu        R = vᵀv        H = vᵀAv
‖Yu‖² = 12,061,116 U + 255,804 R + 9,021 H
```

# 21   The variance constant

Expand one square on vertices and one on edges. Use Section 20 to eliminate the squared matrices. In the first identity Jv vanishes. In the second uᵀX²u = 57R + H.

```
0 ≤ ‖Av − 7v‖² = 105R − 15H
0 ≤ ‖Xu − 64u‖² = 4,096U − 71R + H
```

First H ≤ 7R and then R ≤ 64U. Keeping R in the intermediate bound will let us use the degrees of omitted edges.

```
‖Yu‖² ≤ 12,061,116 U + 318,951 R
‖Yu‖² ≤ 32,473,980 U
```

The factor on constants is the row sum times the column sum. Denote the ratio of the upper bound on the centred space to that factor by q.

```
66 × 22D = 125,220,480
q = 32,473,980 / 125,220,480 = 639 / 2,464
```

# 22   Variance across the base edges

Put ρ = N/T and pₑ = w(e)/D. Choose a uniform base edge and then a uniform far partner. The conditional probability of a colour in K is pₑ. Its mean over base edges is ρ.

Use the integral vectors z = Tw − DN·1 and r = Tχ − N·1. Both sum to zero, and

```
Yᵀr = 22z        ‖r‖² = TNδ
(22‖z‖²)² = (rᵀYz)² ≤ TNδ ‖Yz‖²
```

Substitute Section 21 and cancel the squared norm for nonzero z. The zero case is immediate. Normalizing by 3T = BD gives

```
(1/B) Σₑ (pₑ − ρ)² ≤ (639/2464) ρ(1−ρ)
```

The bound allows several colours at one base and a colour appearing at every base.

# 23   Colour collisions and incidences

Given a uniform random base edge, sample two far partners independently with replacement. Apply Section 22 to each individual component K, add the squared mean and sum. This bounds the probability of the same colour.

```
Pr(same colour) ≤ q + (1−q) Σ_K ρ_K²
```

Alternatively bound support size directly. If a family has positive weight on E edges, its proportions sum to Bρ. By Cauchy and Section 22,

```
(Bρ)² ≤ E Σₑ pₑ² ≤ EB [qρ + (1−q)ρ²]
E ≥ 2464 BN / (639 T + 1825 N)
```

Rounding up for each component and summing gives a lower bound for the incidence count I. One can take the stronger of this and Study 879, Section 8, separately for each component.

For instance, if no component holds more than half the states, the sum of squared proportions is at most one half. The collision probability is then at most 3,103/4,928.

# 24   Missing edges and outside hexagons

Select any m edges absent from the support. The set need not be exhaustive. It may consist only of omissions with both ends in the support. Use E ≤ B−m and N = T−δ to get

```
δ (639B + 1825m) ≥ 2464 Tm
```

Both columns below give guaranteed lower bounds on δ rounded up to multiples of ten. The left comparison uses the capacity formula of Study 879, Section 8, without an extra minimum degree assumption.

```
m               §8 / 879          §24 / 880
100            5,731,580         11,050,720
1,000         57,037,900        107,532,190
5,000        279,014,040        480,205,400
10,000       542,589,480        847,238,720
20,000     1,023,424,570      1,371,297,780
```

For δ at most one million this gives m ≤ 9. Section 18 uses openness and overlaps to reduce that bound to two.

# 25   Using the shape of the missing edges

For the selected missing set F let a, b and f count its ordered distinct pairs of types 1, 2 and 3. Let g be the squared norm of Y applied to the indicator of F. The image vanishes on K. Section 19 and Cauchy on the δ outside coordinates give

```
g = 12,591,040 m + 274,120 a + 9,295 b + 274 f
(1,897,280 m)² ≤ δ g
```

Let d be the degree vector of F, d₂ = dᵀd and h = dᵀAd. The four entries of MᵀAM give h = 2m + 2a + b. Thus

```
d₂ = 2m + a        f = m² − m + d₂ − h
```

The formula needs only the positions of the omitted edges and also covers families containing closed components.

At fixed m the coefficient of an ordered incident pair exceeds that of a far pair by 273,846. The concentration of omissions at a few vertices therefore matters for this bound.

# 26   Extra loss from a degree cap

Centre the indicator of F by subtracting m/B in every coordinate. Apply Section 20 and use primes to denote U, R and H multiplied by B.

```
U′ = Bm − m²       R′ = B d₂ − 114m²
H′ = B h − 6,498m²
Bg − 125,220,480 m²
    = 12,061,116 U′ + 255,804 R′ + 9,021 H′
```

If missing degrees are at most r, then d₂ ≤ 2mr. The first bound of Section 21 yields

```
Bg ≤ 125,220,480 m² + 12,061,116 U′
     + 318,951 (2Bmr − 114m²)
```

At m equal to ten thousand and r equal to ten, g is at most 267,315,206,153. Substitute in Section 25 and round up to a multiple of ten.

```
δ ≥ 1,346,601,810 > T/2
```

As another example, a matching of one thousand omitted edges forces δ of at least 266,087,360.

# 27   Checks and the surviving case

Starting with 30 edges on eighteen points, the program tests every possible addition and finds six candidate chords. Among their 64 subsets the counts surviving girth are 1, 6, 15, 18 and 9 for zero through four chords. It simulates three flips on these 49 patches, supplying fresh common neighbours as needed. This does not certify a Moore completion.

Independently, far pairs generate all 5,250 states in the degree-seven Moore graph. The program checks all three tables on 30,625 ordered edge pairs. A separate test checks 225 ordered pairs in Petersen.

With P zero the one-colour data N = T and w = D everywhere pass these bounds. They do not construct a graph. A remaining task is to force a colour split or a load deficit from actual flips while controlling the outside mass.

# 28   Formal and reproducible scope

P880.lean uses Std in Lean 4.19.0. From an induced twelve-point chart, girth conditions and specified meetings, Frame proves distinct second insertions, forced chords and third-step multiplicity.

Load derives packing and complement bounds from row counts and path totals. Three sums three-bit copy membership records to eliminate P. Bridge links the complement tables to a shared copy list and proves the single-edge threshold and three-edge restriction.

Energy proves Cauchy for natural-number lists, the variance and omission deductions from moment data, and the ten-thousand-edge result with degree cap ten.

Deriving the inputs from the host, reindexing paths, the pair tables, copy overlap caps, matrix identities and the variance cross term remain paper arguments. Compilation covers the stated Lean implications. The archive includes source, axiom reports, independent checks and page digests.
