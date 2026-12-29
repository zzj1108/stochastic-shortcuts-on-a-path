# Correction bounds and the all-even case

*Triple overlaps and distinct endpoints in Petersen counts*

Zijia Zhang  ·  2026-12-30  ·  Working paper, not peer reviewed

Research, writing and formalization assisted by ChatGPT.

Suppose a simple strongly regular graph with parameters (3250,57,0,1) exists. Must it contain an induced Petersen graph? We test the zero-copy hypothesis from two directions.

## Upper bounds for corrections

Let P count induced Petersen copies and d count tables with nonzero correction. Sections 2–3 give two upper bounds valid in every branch. One uses only parity, nonvanishing and overlap of triple weights. The other clips magnitudes at four and subtracts a vertex parity cost. Both depend on transport data.

## The all-even branch

When every table contains an even number of even permutations, the host and transport identities of the earlier studies yield

```
30P + 2d ≥ 4816 + m              5P + 2d ≥ 3300
```

Here m counts odd corrections. Without corrections P reaches 660. If P vanishes, d reaches 2408 and the sum of clipped absolute triple weights reaches 1714. The previous bounds were 454, 2229 and an unclipped 1486 respectively.

The main step extracts directed exceptional pairs with distinct starts and distinct ends from the rank of a quartic matrix. This permits simultaneous spectral constraints at both ends. Lean checks the arithmetic argument from explicit graph inputs. Zero copies remain possible under these tests.

# 1  Triples and tables

## From the graph to transport

Let A be the adjacency matrix of the host. Adjacent vertices have no common neighbor. Distinct nonadjacent vertices have a unique common neighbor called their center. There are no triangles or quadrangles. The 3250×3192/2 tables correspond to unordered nonedges.

At a nonedge uv fix the center and send the other 56 neighbors of u to those of v by the unique matching. Compose around a triple of pairwise nonadjacent vertices having no common center. Revised Study 621 removes three specified fixed points, leaving a permutation of 54 symbols. Changing origin or reversing orientation preserves cycle type.

Each such unordered separated triple τ occurs once in each of three tables. Write w for the transposition count in its cycle decomposition less the indicator of an even permutation. Each table has 3080 terms. Let e count even permutations, δ sum the weights w and p count Petersen copies containing the pair.

## The hexagon identity

Choose two of the 56 matching edges and join the cross pairs through their centers to obtain a hexagon. By Studies 442, 443 and revised 621 each of the 1540 choices gives a copy or a transposition in a separated transport. Each copy, counted once by vertex set, has 30 nonedges. Thus

```
p+δ = 1540−e                 ∑ p = 30P
d = # {δ ≠ 0}        m = # {δ odd}        b = # {e ≠ 1540}
```

All-even refers only to the counts e. In that case δ and p have equal parity. If also P vanishes then δ=1540−e table by table, giving d=b and m=0.

# 2  An upper bound without signs

## Two capacities

Let E count separated triples of nonzero even weight and F those of odd weight. At table i let the corresponding incidence counts be uᵢ and vᵢ. Let zᵢ indicate a nonzero correction and let mᵢ be the parity bit of the correction, so mᵢ=vᵢ mod 2.

```
2zᵢ ≤ 2 min(1,uᵢ) + min(2,vᵢ) + mᵢ
```

With a nonzero even term the right side is already at least two. Otherwise a nonzero correction needs a term, and a single term gives mᵢ equal to one. Let U and V sum the positive parts of uᵢ−1 and vᵢ−2 respectively. Triple counting gives

```
2d ≤ 6E + 3F + m − 2U − V
```

## Replacing overlaps by packing numbers

Within the E class take a largest subfamily using each table at most once and call its size α. In the F class allow at most two uses and call the maximum β. Deleting a triple incident with an overfull table decreases total excess by at least one. At most U and V deletions respectively suffice.

```
E ≤ α + U          F ≤ β + V
2d ≤ 4E + 2α + 2F + β + m
```

Exact maximum subfamilies are unnecessary. Any upper bounds can be substituted. For example, h tables meeting every nonzero even triple imply α at most h. For odd triples the same condition gives β at most 2h.

As an example let three nonzero even triples share one table and use six other tables once each. Then E=3, U=2 and α=1. Both bounds give at most seven corrections, attained when all three weights are positive. This is an abstract incidence example.

# 3  Clipping and parity costs

## Four units per table

Use K for the total clipped per triple and D for the total obtained by first collecting absolute values per table and then clipping. Let nᵢ indicate a negative odd correction.

```
K = ∑_τ min(4, |w|)          D = ∑_i min(4, ∑_{τ∋i} |w|)
∑_i min(4, |δ|) ≤ D ≤ 3K
```

Give each correction a representative aᵢ. Use two for a nonzero even correction, one with the appropriate sign for an odd correction, and zero for zero. Mark tᵢ if the correction differs from its representative by two modulo four.

```
aᵢ = 2zᵢ−mᵢ−2nᵢ          δ ≡ aᵢ+2tᵢ (mod 4)
min(4, |δ|) ≥ 2zᵢ−mᵢ+2tᵢ
```

With a jump, an even correction has magnitude at least four and an odd one at least three. Without a jump the minimum suffices.

## Checking each vertex

At vertex v sum zᵢ, mᵢ and nᵢ over incident tables to obtain c, mᵥ and nᵥ. Let Fᵥ count incident odd triples. Each triple containing v contributes twice, so mᵥ is even and the row sum of corrections is 2Fᵥ modulo four.

```
O = # {v : c + mᵥ/2 + nᵥ + Fᵥ is odd}
```

The displayed parity is that of the number of jumps at v. A jump pays for only two endpoints. Consequently

```
2d + O ≤ D + m ≤ 3K + m
```

For example, assigning weight one to all four triples on four vertices gives six corrections of two each, F=4, D=12 and m=O=0, attaining equality. The bound holds in every branch. O uses partial information about corrections and may be dropped. D and K use only magnitudes, while m can be read directly from odd triples.

# 4  Inputs for the all-even branch

From here on assume all e even. Write f=e−1540 and call nonedges with nonzero f exceptional pairs. The degree r counts these pairs at a vertex. Let S be the set of their endpoints, of size s. Vertices outside S are clean. The correction degree c from Section 3 need not equal r.

## A matrix premise open to separate review

Sections 1–3 of Study 638 give a real matrix G supported on host edges with entries there equal to plus or minus one. Its transpose equals εG with ε equal to one or minus one. Write I for identity.

```
M = εG²−57I          Q = M²−55M−3192I
QG = GQ               Q(i,j) = 2f(i,j)M(i,j)    [nonedges]
```

On nonedges M is the matching sign. Multiplying the corresponding entry of M² by that sign gives 55 positive common-center terms and a separated sum 2e−3080. This yields the display. Q is symmetric with zero diagonal. Its host-edge entries must be retained.

On directed host edges set h(i,j)=Q(i,j)/G(i,j). Take h to be any attained ratio in the symmetric case and zero in the skew case. We use the spectral rank bound of Studies 683 and 788.

```
R = Q−hG                rank R ≥ 1231
```

## Two degree bounds

Reading QG=GQ on a host edge equates the two angular sums of f centered at opposite ends. The multiplicity p has the same property since both sums are twice the number of copies through that edge. So δ also has it. Studies 666, 689, 731 and 732 give

```
∑ max(0,r−4) ≤ 4(b−s)         ∑ max(0,c−4) ≤ 4(d−s₀)
```

Here s₀ counts vertices of positive correction degree.

# 5  Reference vertices and a local inequality

Let q count host neighbors in S. For an integer k from 2 to 56 let C consist of vertices with at most k clean neighbors. Let a count host neighbors in C and jₖ count vertices with r greater than k.

```
C = {v : q(v) ≥ 57−k}          a(v) = # (N(v) ∩ C)
```

## Incoming edges at one center

For w outside C take two distinct clean neighbors z and z′. The commutation equation at z,z′ has only the path through w left, giving h(z,w)=h(w,z′). In the symmetric case all ratios out to clean neighbors share a value λ(w). In the skew case at least three such neighbors give pairwise opposite real numbers, hence zero.

If v touches w and r(v)≤k then h(v,w)=λ(w). This is immediate for a clean vertex. Otherwise each exceptional partner blocks at most one clean neighbor of w, since two common neighbors would give a quadrangle. Choose an unblocked z among more than k clean neighbors and read the equation at v,z.

## The two ends of an exceptional pair

Take an exceptional pair uv with r(v)≤k. Among clean neighbors of u discard the center of u,v, leaving at least 56−q(u). Each remaining z is nonadjacent to v. Its center w with v is distinct for different z by absence of quadrangles.

At most a(v) centers lie in C. Elsewhere h(v,w)=h(w,z), so the principal terms cancel. The nonzero term from u needs another exceptional partner of v. Distinct z require distinct further partners or one would share two neighbors with u. This recovers the estimate of Study 684.

```
q(u) + a(v) + r(v) ≥ 57
```

# 6  Extracting two sets of distinct endpoints

## A large component after deletion

Suppose jₖ≤J with 0≤J≤603 and put h₀=1206−2J. If C contains at least h₀/2 vertices take exactly that many as C′ and set X and Y empty. Otherwise use C′=C and proceed as follows. Write l for the size of C′.

Delete C and all vertices with r above k. At least 2647 vertices remain. Study 789 leaves at most 12 outside a largest component. Indeed, given two groups of components each of size at least 13, shrink them to a combined size 2647 and write u,v for the sizes. Applying the centered norm 15 of 2A+I gives

```
13225uv ≤ 225(3250−u)(3250−v)
```

At fixed sum even the endpoint with smaller side 13 violates this inequality. If each component has fewer than 13 vertices, accumulate them until first reaching 13 to get such a split.

## Retaining rows and columns of a permutation term

Section 5 gives one common host-edge ratio on the large component, zero in the skew case. Use it as h. The real symmetric R has a nonzero principal minor of order its rank since the sum of such minors is the product of all nonzero eigenvalues. Choose a nonzero permutation term of this minor.

Dropping terms starting or ending outside the component loses at most 2(J+l+12) entries. Diagonal and host-edge entries vanish inside, so all survivors are directed exceptional pairs. Retain x of them and let X collect starts and Y ends.

```
x = h₀−2l ≤ 1231−2(J+l+12)            |X|=|Y|=x
```

Both sets lie in S and avoid C′. They may overlap. Sum Section 5 over the entries. The empty case for large C satisfies the same inequality.

```
∑_X q + ∑_Y a ≥ (57−k)x
```

# 7  Bounding two neighbor sums together

Work over the reals. Put n=3250 and B=2A+I. Set names also denote indicator vectors. Since A²+A is 56I plus the all-ones matrix, B acts as 115 on constants and its square on their orthogonal complement is 225I. Use the unnormalized variance V below.

```
V(z) = n∑ zᵢ²−(∑ zᵢ)²
n⟨Bz,y⟩ ≤ 115(∑zᵢ)(∑yᵢ)+15√(V(z)V(y))
```

## Using a nonnegative multiplier λ

Shifting the operator in Section 6 gives the first line. The extra x comes from X lying in S. The set Y misses C′, which equals C whenever x is positive. The threshold on q in C′ gives the second line.

```
⟨BS,X⟩ + ⟨BC′,Y⟩ ≥ (115−2k)x
⟨BS,C′⟩ ≥ (114−2k)l
```

Add λ times the second inequality to the first. Test against X+λC′ and Y in the two terms. Retaining disjointness of X and C′ yields

```
V₁ = n(x+λ²l)−(x+λl)²
H = [(115−2k)n−115(s+l)]x + [(114−2k)n−115s]λl
H ≤ 15√(s(n−s)V₁) + 15√(l(n−l)x(n−x))
```

A cover size alone loses the x distinct columns and does not supply these two estimates together. No statistical independence of the endpoint sets is assumed.

# 8  Quadratic certificates

## From radicals to integers

Take integers L≥0 and a,b′,d′ positive. In this section these specify λ=L/d′, α=a/d′ and β=b′/d′, unrelated to the packing numbers. Bound twice the square root of uv by αu+v/α for nonnegative u,v, using β on the second radical. Put

```
Pₛ(l) = −2H + 15[αs(n−s) + V₁/α + βl(n−l) + x(n−x)/β]
```

Section 7 forces Pₛ(l) to be nonnegative. For an upper endpoint t of s the following two inequalities permit replacement of s by t.

```
230h₀d′ ≥ 15a(2t−n)         230Lh₀ ≥ 30a(2t−n)
```

Indeed the derivative in s is 230(x+λl)+15α(n−2s). It is smallest at s=t and then affine in l, so the endpoints zero and h₀/2 suffice.

## Excluding all center counts at once

Substitute x=h₀−2l and put p(l)=ab′d′Pₜ(l), the Lean function poly. This polynomial has integer coefficients and degree at most two. To avoid division by two write twice p as w+vl−ul².

```
u=2p(1)−p(0)−p(2)      v=2[p(1)−p(0)]+u      w=2p(0)
u>0,  v²+4uw<0   ⇒   4u(w+vl−ul²)=v²+4uw−(v−2ul)²<0
```

Such a certificate excludes jₖ≤J and proves jₖ≥J+1 whenever s≤t. Each entry stores k, J+1, L, a, b′ and d′ in order. For example at t=2300 and k four the following entry gives j₄ at least 263.

```
(4, 263, 2933, 1625, 1168, 1000)
```

# 9  Three sums of degree tails

Throughout, jₖ counts vertices with r strictly greater than k. For each integer interval of s, evaluate every certificate at its right endpoint t and the cost of s itself at its left endpoint. Unlisted tails contribute nonnegatively.

## Three families of interval certificates

Let o count vertices of odd exceptional degree r. The first two families start at s=1400 and the third starts at 580.

```
4s + ∑ jₖ ≥ 9629        k = 4,5,…,12
s  + ∑ jₖ ≥ 2571        k = 2,4,…,14
4s + ∑ jₖ ≥ 6600        k = 12,15,…,39
```

The first tail sum is at most the total excess of r above four. Section 4 gives four times b at least 9629, so b reaches 2408. The second cost per vertex is at most the ceiling of r divided by two. Doubling the sum gives 2b+o at least 5142.

## Small and large supports

If s≤580 a single certificate gives j₂≥590, impossible. If s≤1400 another gives j₁₂≥483, hence 2b≥13×483, sufficient for both earlier conclusions. Beyond the last interval of each group the s term alone suffices.

```
(2, 590, 2419, 404, 395, 1000)         t=580
(12, 483, 2251, 804, 723, 1000)        t=1400
```

The groups have 41, 7 and 25 intervals and use 113, 11 and 152 entries. Including the two initial tests gives 278 entries. The full lists are in P852.lean.

# 10  From exceptional pairs to corrections

## Counting at a table

Under all-even parity, p and δ have the same parity. An uncorrected exceptional pair needs p at least two. A correction contributes two units and an odd correction still needs p at least one. Hence

```
30P+2d ≥ 2b+m ≥ 4816+m
```

A positive guarantee for P from this formula needs an upper bound on d. Section 2 eliminates both d and m to give the test below.

```
30P + 4E + 2α + 2F + β ≥ 4816
```

## Why clipping at four preserves the second bound

By Study 682 the graph of nonedges with f congruent to two modulo four has even degrees. To recall why, Study 681 gives entrywise divisibility of Q by four. Divide over the integers before reducing modulo two to obtain a symmetric zero-diagonal matrix Z commuting with A. Since A²+A is all ones, Z has constant row sum.

The diagonal of AZA vanishes by alternation. The diagonal of ZA² is the sum on host edges plus the full row sum of Z. Thus the nonedge portion has even degrees as required. Each vertex of odd r touches a nonzero f divisible by four. Each such pair serves at most two vertices.

```
5142 ≤ 2b+o ≤ ∑ min(4, |f|) ≤ 30P+D ≤ 30P+3K
```

f

# 11  High degrees and copy incidences

At vertex v let pᵥ count copies containing it. Each such copy has six nonneighbors of v. On an exceptional table with zero correction the multiplicity reaches two. Hence

```
r ≤ 3pᵥ+c             ∑ pᵥ=10P
```

## The base cost at uncorrected vertices

If r is positive and c zero, at least one copy contains v. In any such copy all six far vertices must occur again with v. Two distinct copies through v share at most two far vertices, hence pᵥ reaches four.

We use the closure test of Study 679. Represent Petersen vertices by two-subsets of a five-set with adjacency by disjointness. Intersections are closed under unique common neighbors of distinct nonadjacent vertices. Fix a root, enumerate subsets of the other nine vertices and exclude the full graph. The 23 proper closed sets through the root contain at most two far vertices each. The checker repeats this test.

## From four thresholds to ten

Let u count thresholds below r in the third family of Section 9. If u is positive then r reaches 10+3u. When c vanishes, three times pᵥ is a multiple of three and reaches 12+3u. For positive c, three times pᵥ plus the excess of c over four reaches r−4. Combining these cases and u zero gives

```
12[r>0]+3u ≤ 3pᵥ+12[c>0]+max(0,c−4)
```

By Sections 4 and 9 the right side sums to at most 30P+12s₀+4(d−s₀)≤30P+12d and the left to at least 19800. Thus

```
5P + 2d ≥ 3300                 d=0  ⇒  P ≥ 660
```

# 12  What the two branches still allow

## All-even with zero copies

Now d=b and m=0. Sections 2, 3, 9 and 10 give the interval and necessary conditions below.

```
4816 ≤ 2d ≤ min(4E+2α+2F+β, D−O)
5142 ≤ D ≤ 3K                 K ≥ 1714
2d+o ≥ 5142                  o ≥ max(0,5142−2d)
```

For example, if d equals 2408, at least 326 vertices have odd exceptional degree. At least 163 nonzero corrections are then divisible by four. Every such vertex requires an incident table of this kind, which two endpoints may share.

Here O=o. Section 10 gives zero row sums of f modulo four. Since δ=−f, every Fᵥ in Section 3 is even. If all nonzero corrections have magnitude two then o must vanish, forcing d at least 2571.

## With odd tables

When some e is odd, Study 851 still applies. Zero copies require at least 1352 odd tables and F at least 452. The upper bounds in Sections 2 and 3 remain valid. The all-even threshold 2408 cannot be transferred directly to this branch.

Consequently one sufficient test for a copy is F less than 452 together with K less than 1714. The latter condition can be replaced by D less than 5142. The hypotheses of these tests have not been shown to hold universally.

The coarse estimates still allow coverage of every table. We have no unconditional numerical ceiling below all 5,187,000 tables and no decision on existence of the degree-57 Moore graph.

# 13  Formal scope and independent checks

## Statements checked by Lean

P852.lean imports only Std and reports axiom dependencies for 36 theorems. The theorem globalUpper sums the capacity costs for a list of tables given triple counts and packing deletion bounds. The lemmas jump, rowResidue and parityCharge check local parity. The theorem negQuad proves the discriminant test. The kernel evaluates check1 through check3 and two initial certificates. The theorem series verifies interval coverage and tail aggregation.

The theorem accounting sums over lists satisfying local vertex conditions. The theorem ladder combines three thresholds through Ledger. The theorems rankConsequences and combine use the stated table and clipping costs. Their last slack parameter is Λ=3K−D, called slack in the code.

## Inputs requiring review

Input requires a center count making the quadratic nonnegative when parameters are admissible, support does not exceed the endpoint and the tail falls short. Sections 4–8 construct it on paper. Lean does not derive this interface from the host. Matrix recovery, the rank bound, permutation extraction, mixing, polynomial interpolation and the link between tables and the graph require review here or in earlier papers.

## Replay

Extract proof.zip and run sh replay.sh with Lean 4.19.0 and Python 3.12. The independent check.py bounds the two radicals in Section 7 separately by integer square roots rounded safely upward across 73,448 center counts. It also checks closure and 2,401 abstract signed configurations.

These checks seek derivation or transcription errors. They neither construct a degree-57 host nor exhaust actual transports. Numbered studies are indexed in the repository papers directory.
