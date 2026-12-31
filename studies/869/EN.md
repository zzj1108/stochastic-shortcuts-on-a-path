# Recovering branch matchings and counting Petersen copies

*Local forcing, global counts and twelve sharp examples*

Zijia Zhang  ·  2027-01-01  ·  Working paper, not peer reviewed

Research, writing and formalization assisted by ChatGPT.

Assume a Moore graph of degree 57 and diameter two. At an arbitrary root, reveal every matching with at least one end in a selected set of branches. How many branches suffice to recover the rest?

Theorem 1. Any ten prescribed branches lie in some set of eighteen from which short-path exclusions and singleton choices recover every matching among the remaining thirty-nine. With four prescribed branches, sixteen suffice.

Theorem 2. If the mean number of false candidates after the first pass over all sets of sixteen branches at a root is at most 684, at least 3695 Petersen copies contain that root.

We extend each of the twelve local graphs of Study 868 by two branches so that joining the final pair forces a copy. The mean condition remains open.

# 1  The data and the quantifiers

Let G be a simple strongly regular graph with parameters (3250,57,0,1). Fix a root o. Its 57 neighbours are parents. The 56 other neighbours of each parent are the children in that branch. Count Petersen copies by vertex sets, with totals P in G and Pₒ through o.

Branches are labelled and child identities fixed. Reveal matches inside B and from B to its complement. Hide matches with both ends outside B. The last column gives a lower bound on the fraction of successful sets of the given size containing the prescribed set.

```
prescribed k     total b     hidden     success
      0             16          41        > 19%
      4             16          41        >  6%
      8             17          40        > 10%
     10             18          39        > 17%
```

These assertions hold at every root for every prescribed set. B may depend on the graph. They do not guarantee every choice works or that internal matches of ten branches alone suffice.

# 2  Geometry of the children

Distinct parents cannot share a child, since that would close a quadrangle through the root. There are 3192 children. A child y is nonadjacent to any other parent i. Their unique common neighbour is the match yᵢ of y in i. Uniqueness in reverse makes each branch pair a perfect matching.

Children within one branch cannot be adjacent. For nonadjacent children y,z in distinct branches the unique common neighbour is a child in a third branch. Write μ for this common neighbour.

## Immediate exclusions

Take prospective partners y,z in two unjoined branches U,V. A known simple path of length two or three between them forbids the match. Otherwise a triangle or quadrangle would result.

In the first pass a two-step path uses one branch in B, and both internal children of a three-step path lie in B.

# 3  Counting without knowing the answer

Write b for the size of B. Make one 56 by 56 candidate array per unordered pair of branches outside B. In the first pass use only the initial edges for every array. Let L(B) count the surviving cells and put

```
F(B) = L(B) − 56 binom(57−b,2).
```

For data from G exactly 56 true entries survive per array. Thus F(B) counts surviving nonedges, and is computable just from the cell counts.

## Propagation

Whenever a row or column has a single candidate, add its edge and delete the other candidates of that row and column. Use all known edges to exclude new two- and three-step paths. Repeat to stability.

For completable data each added edge belongs to every completion. An empty row or column rules out the data. After full recovery the graph axioms can be checked separately.

# 4  Fifty-four paths for one nonedge

Let y,z belong to distinct branches U,V and be nonadjacent. Let W contain their common neighbour. For any of the 54 branches i outside U,V,W, the point yᵢ cannot meet z, by uniqueness. Write

```
μ(yᵢ,z) = zⱼ,         π(i)=j.
```

Here j differs from i. If j=U then yᵢ has two matches y and zⱼ in U. If j=W then zⱼ also meets y, giving a triangle. The value V is impossible as well.

Swapping y,z gives the inverse. Thus π is a fixed-point-free permutation of 54 branches, constructed directly in the child layer.

The false candidate y,z survives the first pass exactly when B avoids U,V,W and contains no pair i,π(i). Thus survival is an independent-set condition on permutation cycles.

# 5  One unresolved endpoint forces many more

Call a true edge unresolved if it remains unknown at stability. Let y,w be such an edge with w in V. There is a false alternative z to w for y in V, since a singleton would have been fixed.

For each i in B apply Section 4 in reverse to obtain

```
z — zᵢ — fᵢ — y,         fᵢ = μ(zᵢ,y).
```

The first two edges are known. If the last were known, y,z would have been excluded. Thus y,fᵢ is unresolved. The branch of fᵢ differs from V. Different i give distinct fᵢ by injectivity of the inverse permutation.

Including y,w, every unresolved endpoint has at least b+1 unresolved incident edges. Let S consist of those endpoints and let n be its size. Choose one false alternative at each oriented unresolved edge. Each false cell can be chosen at most twice. Hence

```
(b+1)n ≤ 2 F(B).
```

# 6  A second moment for unresolved vertices

Let d(v) count neighbours of v in S, and e be the sum of d(v) over S. Section 5 gives e≥(b+1)n. Every ordered pair of distinct nonadjacent members of S has one common neighbour. Consequently

```
Σ d(v)² + e = 56n + n².
```

Use the following groups with q=57−b. The root and parents in B have d zero. Each child in S has one neighbour in every visible branch and one in every other hidden branch.

```
group                     size         sum of d
hidden parents              q                n
visible children           56b              bn
S                           n                e
other hidden children    56q−n          (q−1)n−e
```

For each group choose a possibly different nonnegative integer a and apply the integer inequality

```
d² ≥ (2a+1)d − a(a+1).
```

# 7  Three thresholds for direct use

The three parameters apply to hidden parents, visible children and other hidden children. For S use a=b+1. The coefficient of e on the left after substitution in Section 6 is positive, so use e≥(b+1)n.

```
b    first interval     second interval     third interval
16   1–293  (2,0,0)    294–628 (13,9,6)    629–697 (17,12,10)
17   1–328  (2,0,0)    329–692 (18,9,7)    693–771 (19,13,11)
18   1–365  (2,0,0)    366–766 (17,10,8)   767–846 (21,15,12)
```

On each interval [l,h] substitute n²≤(l+h)n−lh to obtain a contradiction. Hence if an unresolved edge remains at stability,

```
b                  16          17          18
n at least         698         772         847
F(B) at least     5933        6948        8047
```

Strictly fewer than the last row suffice for recovery. These sufficient thresholds carry no optimality claim.

# 8  Opposite paths and Petersen copies

Fix distinct branches i,j. Choose two matching edges a—d and b—c with a,b in i. Put y=μ(a,c) and z=μ(b,d). The crossed ends are nonadjacent, so these common neighbours are outside i,j and are distinct.

If y,z share a branch, opposite vertices in the following hexagon belong to the same branch. Adjoining the root and the three parents gives a Petersen graph. Its nonedges already have common neighbours inside it, so it is induced.

```
y — a — d — z — b — c — y.
```

If y,z lie in distinct branches, an edge between them would close the first three steps into a quadrangle. The permutation in Section 4 swaps i,j. Conversely the two paths recover the chosen matching edges uniquely.

Each copy through the root admits three branch pairs. Summing the transposition count t of π over unordered cross-branch nonedges gives

```
Σ t + 3Pₒ = 1540 binom(57,2) = 2457840.
```

# 9  Preserving a prescribed set

Fix a required set K of size k. For any false cell y,z surviving the first pass with K, the three branches U,V,W lie outside K. Put

```
c = card(π(K) ∩ π⁻¹(K)),      d=k−c.
```

Adding b−k branches excludes predecessors and successors of K. Removing K together with those neighbours leaves 54−3k+c vertices. The permutation now consists of cycles and at most d paths, with an isolated vertex counted as one path.

Indeed each path is preceded by a successor of K which is not also a predecessor of K. Otherwise the first vertex of the path would be in K. Only k−c such successors exist.

Now let t count only the surviving two-cycles. Both swapped branches lie outside K. The injection of Section 8 gives, with q=57−k,

```
Σ t ≤ 1540 binom(q,2).
```

# 10  Bounding overlaps

A large overlap c leaves more vertices. Replacing it by k at every cell would give too loose a bound.

Fix y and two consecutive arcs i→j→l with i,l in K, possibly equal, and j outside K and different from the branch of y. If the arcs belong to π, the two projections of z in j and l are determined.

```
zⱼ = (yᵢ)ⱼ,             zₗ = (yⱼ)ₗ.
```

The projections lie in different branches and z is their unique common neighbour. Each such ordered triple therefore identifies at most one z for the given y.

There are 56q choices of y, k² ordered end pairs and q−1 middle branches. Reversal replaces π by its inverse and preserves c. For unordered cells,

```
Σ c ≤ 56 k² binom(q,2).
```

The estimate uses the paths in both directions.

# 11  How many cells survive K

Fix y outside K. In each prescribed branch i mark yᵢ and all (yⱼ)ᵢ with j in K distinct from i. Each branch has exactly k marks since a repetition would close a triangle or quadrangle.

Let z range over the children in the other q−1 unprescribed branches. Let h(z) count adjacent marks. Positive h means exactly first-pass exclusion, and each mark has one match in each such branch.

```
Σ h = k²(q−1),           Σ h(h−1) ≤ k³(k−1).
```

For the second inequality each ordered cross-branch pair of marks has at most one common neighbour. Marks on the same branch cannot both meet z. Sum 2h≤h(h−1)+2 over positive h and subtract one real cell per branch to get

```
Z = (55−k²)(q−1) + k³(k−1)/2,
H ≤ 28 q Z.
```

Z bounds false survivors per y and H counts unordered false survivors in total.

# 12  Independent sets in paths and cycles

Use the number of independent sets of size h as coefficient of degree h. Multiply across components. Write Lₙ and Cₙ for paths and cycles on n vertices. A two-cycle permits either endpoint or neither.

```
L₀=1,     L₁=1+X,      C₀=2,     C₁=1,
Rₙ=Rₙ₋₁+X Rₙ₋₂,       C₂=1+2X.
```

Split paths according to their last vertex. Fixing a vertex of a cycle gives Cₙ=Lₙ₋₁+X Lₙ₋₃ for n≥3, implying the same recurrence. The cycle seeds at zero and one are formal.

## Bounds without two-cycles

For unions of cycles of lengths at least three on up to 54 points, the upper bound uses fours with the remainder added to the last cycle. The lower bound uses threes in the same way. Take 1 on zero points. Sizes one and two are infeasible and three gives one triangle.

# 13  Verifying the polynomial comparisons

Let Qₙ be the preceding cycle upper bound, set to zero for infeasible sizes. Define U(n,d) for at most d paths and cycles of length at least three.

```
U(n,0) = Qₙ
n≤d          (1+X)ⁿ
n=d+1        (1+X)ᵈ⁻¹ L₂         (d>0)
n=d+2        (1+X)ᵈ⁻¹ L₃         (d>0)
n≥d+3        (1+X)ᵈ Qₙ₋ᵈ
```

Try every first cycle length r≥3 and check Cᵣ Qₙ₋ᵣ≤Qₙ coefficientwise. Reverse the comparison for the lower bound with feasible remainders. For paths verify the following coefficientwise inequalities and use induction.

```
U(n,d−1) ≤ U(n,d),
Lᵣ U(n−r,d−1) ≤ U(n,d)          (1≤r≤n).
```

We check 0≤d≤10 and n≤54−2d. Section 9 leaves at most 54−3d vertices, within this range.

# 14  From polynomials to averages

Given c,t put N=54−3k+c. Remove the t two-cycles first. The number w of selections of size b extending a false survivor satisfies

```
w ≤ [X^(b−k)] (1+2X)^t U(N−2t,k−c)
  ≤ A + Bc + Ct.
```

The second line uses the following constants for every 0≤c≤k and 0≤2t≤N. Here B denotes a numerical coefficient.

```
k    b          A             B             C
0   16    41090145024           0     30124494137
4   16      278735456   134632296       205254211
8   17        1778806     1482122         1771672
10  18         161075      194265          242332
```

There are 470 numerical checks. Each surviving cell contributes w to the sum. Over all b-sets containing K, Sections 9–11 give

```
Σ F(B) ≤ A H + B Σ c + C Σ t.
```

# 15  Proof of the recovery theorem

There are binom(57−k,b−k) choices. Divide the bound in Section 14 by this number. Mean bounds are rounded up. Failure thresholds come from Section 7.

```
k    b     selections          mean ≤    failure ≥
0   16    57902201338905        4768        5933
4   16      266783135710        5550        5933
8   17        2054455634        6218        6948
10  18         314457495        6661        8047
```

Each failing set contributes at least its threshold. Thus the failure fraction is at most the mean bound divided by that threshold. This proves all four proportions of Section 1 and Theorem 1.

For ten prescribed branches, if all matches incident to any queried branch can be read from a complete graph, adding eight uniformly succeeds with probability above 17% in one trial. This supplies no missing observations by itself.

# 16  A lower bound from false survivors

Let Sₒ sum F(B) over all sets of sixteen branches at o. For each π of Section 4 let t count all two-cycles. The remaining 54−2t vertices lie in cycles of length at least three, excluding t=26.

Use the cycle lower bound of Section 12, multiply by (1+2X)^t and take coefficient sixteen. Checking each t gives

```
w ≥ 6586148313 + 2954811960 t.
```

Eighteen triangles attain equality for t zero. Three transpositions and sixteen triangles do so for t three. The slope cannot increase at this intercept for unrestricted derangements.

Each branch pair contributes 56×55 nonedges, giving 4915680 in total. The exact count in Section 8 now gives

```
Sₒ + 8864435880 Pₒ ≥ 39637852567014240.
```

# 17  When the lower bound is positive

Let M=57902201338905 count the sets of sixteen branches. If Pₒ vanishes, Section 16 requires

```
Sₒ/M ≥ 39637852567014240/M ≈ 684.56555.
```

Thus Sₒ/M≤684 implies Pₒ≥3695, proving Theorem 2. Strictly fewer survivors in total than the right side of Section 16 already imply positivity, even for certain means above 684.

## Summing over the graph

Each copy has ten vertices. Summing over all roots yields

```
Σₒ Sₒ + 88644358800 P
    ≥ 3250 × 39637852567014240.
```

This test does not require correction tables or W. Our general upper bound on the mean at a root is about 4767.128. This suffices for recovery but is substantially above the positivity threshold. One easy instance cannot replace the average over all selections.

# 18  Forcing on the last matching

Return to a partial graph. Two new branches U,V already meet all old branches. Use only two- and three-step exclusions with old children as internal vertices. Suppose distinct p,q in U have singleton choices r,s respectively in V, with r distinct from s.

If p,s match to the same point a in an old branch i and q,r to the same point d there, then a differs from d. Every matching completion avoiding triangles and quadrangles must contain

```
p — r — d — q — s — a — p.
```

The three opposite pairs lie in U,V,i. This gives a copy through the root. Further branches cannot remove the paths that forced these two cells.

At one root one can count distinct copies by deduplicating the unordered branch triple together with its six children.

# 19  Adding two branches at all twelve lengths

Start with the twelve partial graphs in Section 21 of Study 868. Each contains a ring of m transfers between successive four-cycles of a row permutation. Keep every old edge. Each new branch has a parent and 56 children.

Choose perfect matches from U and V to every old branch, leaving their mutual matching blank. For crossed row pairs with few candidates, try switches or reroute part of a matching along alternating cycles to eliminate alternatives. Recheck short cycles and search for copies at all vertices.

All triangle and quadrangle counts in this table are zero. P₁ counts copies before joining the two new branches. P₂ counts copies after adding the specified 56 edges.

```
old branches    vertices      edges before → after    P₁    P₂
      9             628          3651 → 3707          0     1
     10             685          4324 → 4380          0     1
```

# 20  The forced positions

Old branches and their children are indexed from zero. The old branch of Section 18 is h. Positions p,q belong to U and r,s to V. Here k counts old branches only.

```
m      k      h       p      q       r      s
3     10      6      10     33      34     54
4      9      2       4     49      48      3
5     10      8      39     54      10      1
6      9      8      52     53      33     42
7     10      4      53     55      19     43
8      9      3       4     16      37      5
9     10      0       4     46       9     22
10    10      5      26     29      46     26
11    10      2      42     45      49     44
12    10      5      14     22      39     25
13    10      6      14     26      27     34
14    10      1      29     55      46     14
```

For length fourteen, row 29 of U can match only 46 of V, and row 55 only 14. Old branch 1 supplies the opposite two-step paths. Excluding the other 55 choices for each row gives 12×2×55=1320 short paths to check.

# 21  What the examples establish

At each length the specified extensions are Petersen-free before the join. Every perfect matching between the two branches that respects the short-cycle exclusions produces at least one copy. The supplied matching produces exactly one. The minimum at this last step is therefore one.

This minimum fixes both families of new-to-old matches. We do not know whether the starting graphs embed in a complete Moore graph, whether every choice of the two families forces a copy, or whether a ring must occur at some root. The twelve graphs are separate. Their counts cannot be added for one host.

## Remaining freedom

Starting with ten old branches, this construction adds just two, leaving 45 unspecified. The eighteen-branch theorem requires observations of every match touching the selected branches. The inputs differ.

# 22  How to check the results

Lean 4.19.0 uses the partition into children, matches, unique common neighbours and triangle exclusion. Layer.transport gives the inverse in Section 4, collision recovers z, propagation constructs b+1 distinct unresolved incidences at stability, and twoForced gives the crossed hexagon with its three opposite pairs.

We encode finite polynomials at X=2⁶⁴. Each coefficient is at most 2⁵⁴. Before subtraction add 2⁶³ to each digit of the minuend and check that every high bit remains. This compares coefficients without interdigit borrowing. Python recomputes with integer arrays.

For the graphs, choose a root, three neighbours and two children of the first neighbour. Unique common neighbours determine the other four children. Test the two crossed edges. Each copy must be found on the same vertex set at all ten roots.

# 23  Scope and the next question

Lean checks local geometry, thresholds given the four degree lists, numerical polynomial certificates, averaging from the supplied incidence counts and twelve path certificates. The paper supplies the passage from the graph to those counts, the polynomial interpretation and global multiplicities. Independent programs verify the graph searches and data encoding.

## Next question

After fixing old branches, each pair of new attachments is constrained by the other branches. One can ask which choices would use the same pair of old children and hence cannot coexist. Unconditional positivity still requires proving a trigger in every candidate host.

## Previous work and data

Study 865, Sections 19–20, gives the branch allocation. Study 868, Sections 21–23, supplies the matching data and the completion question.

```
studies/868/matchings.txt
Git 4449ef9405d40719d15bbdd754ee068b53d10a01
```
