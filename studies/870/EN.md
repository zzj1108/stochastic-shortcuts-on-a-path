# Cross-branch exclusion and Petersen detection

*Degree 57 Moore graphs · Local examples and global coverage*

Zijia Zhang  ·  2027-01-01  ·  Working paper, not peer reviewed

Research, writing and formalization assisted by ChatGPT.

Does a fixed transfer ring force a Petersen copy upon adding two branches? For all twelve instances of Study 869 the answer is negative if the attachments to the old branches can vary. A change in two or three rows of a single matching suffices.

With a third branch, individually feasible choices can conflict. We give twelve examples where each pair can be joined separately without a copy, yet every legal joint completion creates at least one. Equality is attained in each example.

In a hypothetical full graph there is a partition at each root into three blocks of 19 branches. Testing each block separately in a single round detects every existing copy somewhere in the graph. We also give an exact counting formula for each claw.

The coverage theorem permits zero copies. An unconditional positive lower bound remains open.

# 1  Two notions of legality

A full graph G is simple with parameters (3250,57,0,1). Each degree is 57. Adjacent vertices have no common neighbour and distinct nonadjacent vertices have exactly one. Fix a root o. Call its neighbours parents. The other 56 neighbours of each parent are its children.

All children are distinct and exhaust the remaining vertices. Children of one parent are independent. A child y is nonadjacent to any other parent. Their unique common neighbour gives its match in that branch. Thus each pair of branches has a perfect matching of children.

A local graph contains the root, selected parents and all their children. Joined pairs carry perfect matchings. Pairs to be joined are empty. Local legality means simplicity and absence of triangles and quadrangles. It requires neither a common neighbour for every nonedge nor extendibility to a full graph.

The ring length m counts transfers between four-cycles of row permutations in Study 868. The graph itself has no four-cycle.

# 2  Small changes evade all twelve forcings

Keep the old graph of Study 868 and the final U to V matching of Study 869. Change only the matching from new branch X to old branch h. Each listed row takes the previous image of the next listed row, cyclically. All other matchings stay fixed. Indices start at zero.

```
m   old   X   h   rows           m   old   X   h   rows
3    10   U   6   33 18          9    10   U   0    4  7 21
4     9   U   2    4  9         10    10   U   5   26 42 41
5    10   U   8   39 51         11    10   U   2   42  5
6     9   U   8   52  7         12    10   V   5   25 28
7    10   U   4   53  3         13    10   U   6   14  0
8     9   V   3   37  1         14    10   U   1   29  3
```

Each resulting graph has 628 or 685 vertices and all selected pairs joined. Direct verification gives zero triangles, quadrangles and Petersen copies in each. A permutation cannot change in one row alone. Ten two-row examples therefore use a minimum change. We make no minimality claim for the other two.

This refutes local forcing from the old graph and final matching alone. The question for attachments extendible to a full graph remains open.

# 3  Two candidate sets

For a visible set B, reveal all child matchings incident to at least one member of B. Other branches are hidden. Keep the parent relations. Write yᵢ for the match of y in visible branch i. Paths below use only revealed child edges.

Fix y in hidden branch U and another hidden branch V. The initial set A₀(y,V) includes precisely the z in V with no known path of length two or three to y. Equivalently, yᵢ differs from zᵢ for every i and yᵢ is nonadjacent to zⱼ for all distinct i,j in B.

For each z test every other hidden branch W. At least one w in A₀(y,W) must have projections different from those of z at every visible coordinate. The surviving z form A₁(y,V).

```
z ∈ A₁(y,V)  ⇔  z ∈ A₀(y,V)  and
∀ W outside B,U,V    ∃ w ∈ A₀(y,W)    ∀ i ∈ B    zᵢ ≠ wᵢ .
```

The witness w may depend on W. All tests read A₀ only. There is no repeated deletion or propagation of forced matches.

# 4  Why cross-branch exclusion is sound

Lemma 1. In any legal completion the true match z of y in V belongs to A₁(y,V).

A known two- or three-step path together with the true edge would form a triangle or quadrangle. Thus z passes A₀. For each W the true match w also passes A₀(y,W). An equality zᵢ=wᵢ would close the quadrangle through y,z,zᵢ,w.

Suppose only r,g remain in A₀(y,V) and only a,d in A₀(y,W). If gᵢ=aᵢ and gⱼ=dⱼ then g has no compatible partner. The two exclusions act together even when i and j differ. Every legal completion must select r.

Solid edges show the proposed choices. Dashed paths use known edges. Either choice of a or d closes a quadrangle with g.

# 5  Reading a copy from two rows

Take distinct p,q in U. Suppose A₁(p,V) and A₁(q,V) are singletons r,s respectively. If a visible branch h supplies the following crossing, every legal completion contains the specified Petersen copy.

```
x = pₕ = sₕ ,      t = qₕ = rₕ ,      x ≠ t .
```

Lemma 1 forces two edges. Now p,r,t,q,s,x form a six-cycle with opposite vertices in the same branch. Adjoin the root and the three parents to obtain the Petersen graph. Its diameter is two, so any extra edge would form a triangle. The copy is induced.

Conversely, at any root of a Petersen graph each parent has two children. Each child has residual degree two. Girth at least five forces a single six-cycle. Children in the same branch must be opposite.

# 6  Twelve instances of joint forcing

Start again from Study 869 without the edits of Section 2. Keep all old attachments of U, replace the matching from V to old branch k, and attach W to every old branch. Withhold all three matchings between the new branches.

```
m    h    p   q    r   s   g    a   d    i   j   k
3    6   33  10   54  34  27   15  33    8   0   6
4    2    4  49   48   3  44    4  50    4   0   8
5    8   39  54   10   1  50    5  39    8   4   9
6    8   52  53   33  42  19   41  52    4   2   2
7    4   53  55   19  43  28   44  53    5   3   7
8    3    4  16   37   5  41    4  13    4   3   0
9    0    4  46    9  22  43    4  33    8   1   5
10   5   26  29   46  26  19   15  26    6   1   0
11   2   42  45   49  44  38   42  43    4   2   2
12   5   22  14   25  39   4   22  47    8   5   5
13   6   26  14   34  27   6   26  31    4   3   3
14   1   29  55   46  14  40   29  38    0   5   2
```

Every row satisfies the crossing of Section 5 and the constraints below. Child indices are local to their own branches.

```
A₀(p,V) = {r,g} ,    A₀(q,V) = {s} ,    A₀(p,W) = {a,d} .
gᵢ = aᵢ ,    gⱼ = dⱼ ,    i ≠ j .
```

Hence g is excluded and the two singletons force a copy. This holds for every legal joint completion of these attachments.

# 7  Separate feasibility and joint necessity

At m=14, if row 29 of U chooses 40 in V, then row 29 of W conflicts with it at old coordinate 0 and row 38 at coordinate 5. No alternative remains in W. Thus 46 is necessary in V. Row 55 must take 14. Branch 1 closes the crossing.

For each case we give four more graphs. Each retains all three attachments to the old graph and joins only one new pair. One joins UV using g. Two join UW, realizing a and d separately. The fourth joins VW. All four are legal and have no Petersen copy at any vertex.

Joining all three pairs in the supplied examples gives exactly one copy. The proof needs only UV and UW. It exhibits a conflict between tables sharing a row. It does not require all three tables to be essential.

```
old    vertices    edges (all joined)    copies
 9       685             4380                1
10       742             5109                1
```

# 8  A permutation for a false candidate

Assume a full graph from now on. Take nonadjacent y,z in distinct branches U,V. Their unique common neighbour u is a child, in branch H. Removing U,V,H leaves 54 labels.

For each remaining i, the match yᵢ cannot meet z since it would be u. The unique common neighbour of yᵢ and z is some zⱼ. Set π(i)=j. The matching structure rules out j=i,V. If j=U then zⱼ must equal y, a contradiction. If j=H then zⱼ=u, giving a triangle.

Reversing endpoints gives the inverse. Thus π is fixed-point-free. This false candidate survives the initial test precisely for B avoiding U,V,H and containing no two ends of an arc.

# 9  How much support a false candidate needs

Lemma 2. Let B have b branches and y lie in hidden U. If a false candidate z in hidden V passes A₁, the A₀ lists at y must contain false candidates in at least b+1 distinct target branches.

For each visible i use the inverse permutation of Section 8 from z to y. It gives a path z,zᵢ,yⱼ,y. The j are distinct and avoid U,V. A visible j would exclude z in the initial test. Hence every j is hidden.

In branch j the true match yⱼ shares the visible neighbour zᵢ with z. For z to pass the joint test there must be another initial candidate in j. It is false. Adding z in V proves the claim.

The b extra candidates need only pass the initial test. Requiring them to survive the joint test would change the one-round algorithm.

# 10  The budget with one prescribed branch

Fix y and a branch h distinct from U. Let F(B,y) count initial false candidates at y over all other hidden targets. It is observable because exactly one true match occurs in each such branch.

```
F(B,y) = Σ [ size(A₀(y,V)) − 1 ] .
```

With only h visible there are 55 targets with 55 nonneighbours each. Exactly one nonneighbour in each shares the match of y in h. This leaves 55×54=2970 initial false candidates z.

For each z we must select h in its permutation. Remove h and both neighbours on its cycle. Set c=1 if h belongs to a transposition and c=0 otherwise. There remain 51+c points in cycles and at most 1−c paths, counting isolated vertices as paths. Let t count remaining transpositions.

Let w(z) count b-sets containing h and avoiding U where z is still an initial false candidate. Double counting gives

```
Σ_B F(B,y) = Σ_z w(z) .
```

# 11  A swap cannot serve two different targets

Fix y and read the permutation from y to z. Consecutive arcs from i to j and from j to l determine z uniquely. The match of yᵢ in branch j must be zⱼ and the match of yⱼ in branch l must be zₗ. They are distinct and z is their unique common neighbour. This works even when l=i.

Thus each unordered label pair can supply a transposition to at most one z, across all its possible target branches. At most 55 labels can pair with h. Remaining transpositions use two labels outside U,h.

```
Σ_z c ≤ 55 ,         Σ_z t ≤ C(55,2) = 1485 .
```

Applying the bounds separately in every target branch could introduce a factor of 55. Fixing the same y allows a single bound across targets. Here and below C(n,k) denotes a binomial coefficient.

# 12  Independence polynomials of paths and cycles

The coefficient of degree k counts independent k-sets. Multiply across components. Write Lₙ and Cₙ for the polynomials of paths and cycles on n points. A transposition allows at most one endpoint.

```
L₀=1 ,     L₁=1+X ,     C₀=2 ,     C₁=1 .
Rₙ = Rₙ₋₁ + X Rₙ₋₂ ,       C₂=1+2X .
```

Split a path at its last vertex according to membership. For cycles of size n≥3 splitting at a vertex gives Lₙ₋₁+X Lₙ₋₃ and the same recurrence. The first two cycle seeds are formal.

Define Qₙ for cycles of length at least three. Take Q₀=1, Q₁=Q₂=0 and Q₃=C₃. For n≥4 write n=4a+r with 0≤r≤3 and use the formula below. Define U(n,d) to allow up to d paths.

```
Qₙ = C₄^(a−1) C_(4+r) .
U(n,0) = Qₙ .
U(n,1) = Lₙ  (0≤n≤3) ,     (1+X) Q_(n−1)  (n≥4) .
```

The four-cycles here are permutation components, consistent with the girth condition in the original graph.

# 13  Checkable coefficient bounds

Check these inequalities coefficientwise. The first row runs to n=54 and both other rows to n=51. Removing one component at a time and inducting on the vertex count proves the bounds of Section 12.

```
Cᵣ Q_(n−r) ≤ Qₙ                        3 ≤ r ≤ n
Qₙ ≤ U(n,1)
Lᵣ Q_(n−r) ≤ U(n,1)                    1 ≤ r ≤ n
```

Extract transpositions separately. The remaining b−1 labels form an independent set after the deletion in Section 10. Hence

```
w(z) ≤ [X^(b−1)] (1+2X)^t U(51+c−2t,1−c) .
```

Lean uses base 2 to the power 64 and compares 55 digits simultaneously. Every coefficient used is at most 2 to the power 54. Adding the high bit of every digit to the upper polynomial before subtracting the lower one prevents interdigit borrowing or carrying. The surviving high bits record the comparisons.

The second computation uses ordinary integer vectors without the high-bit comparison.

# 14  A total bound for one row

For each b use the following majorant for the coefficient of Section 13. For c zero, t runs from 0 to 25. For c one, t runs from 0 to 26. All 53 cases are included, even if some do not arise from a permutation.

```
w(z) ≤ A + D c + E t .
b          A             D              E
16    12214313856    4452682880     9096300544
17    10684047616    4223059456    12815490688
18     7734510080    3311880704    15326716416
19     4606764800    2137673472    15492176128
20     2238356736    1127236352    13135040512
21      876575744     480263168     9232954368
22      271963648     162646528     5289078784
```

Take A at c=t=0. Raise D to cover c=1,t=0. Round the largest required slope over t>0 upward to obtain E. Substitution of the two totals in Section 11 gives

```
Σ_B F(B,y) ≤ S_b = 2970 A + 55 D + 1485 E .
```

This holds for each fixed y,h without averaging over roots or claws.

# 15  How often a specified copy is detected

Theorem 1. Fix a true copy containing root o. Prescribe one parent h as visible and keep the other two U,V hidden. Even with the direction from U to V fixed, at least the fraction below of eligible sets identifies this copy in one round.

```
M_b = C(54,b−1) ,       α_b = 1 − 2 S_b / ((b+1) M_b) .
b           S_b                M_b           α_b >
16     50029416018560        8654327655120    31.98%
17     50994893361280       21094923659355    73.13%
18     45913822254080       47153358767970    89.75%
19     36805545047040       96926348578605    96.20%
20     26215452665600      183649923622620    98.64%
21     16340781670400      321387366339585    99.53%
22      8670959587840      520341450264090    99.85%
```

Proof. For either row of this copy in U, failure to determine its match in V by A₁ costs at least b+1 initial false candidates by Lemma 2. The sum in Section 14 also includes sets containing V. Dropping their nonnegative terms preserves the upper bound. The union of the two failure sets has size at most 2S_b/(b+1). All remaining sets detect the copy by Section 5.

# 16  Global bounds and exact recovery on a claw

Let Dₒ(B) count distinct copies found by Section 5. Count only copies with exactly one visible parent. Either direction suffices. Deduplicate by vertex set. Let Pₒ count copies through o and P all copies.

```
3 M_b α_b Pₒ ≤ Σ_B Dₒ(B) ≤ 3 M_b Pₒ .
30 M_b α_b P ≤ Σ_o Σ_B Dₒ(B) ≤ 30 M_b P .
```

Here B ranges over all b-sets. A rooted copy has three disjoint choices of visible parent with M_b sets each. Theorem 1 yields the first row. Each copy has ten roots, giving the second. Divide the middle total by 30 M_b and round up for a lower bound on P.

Fix a claw o,U,V,h and the visible parent h. Let n be its copy count and T the sum of detections on eligible 20-sets. Each copy corresponds to a transposition of the permutation around U,V,h,U. Thus n≤28.

```
0 ≤ n − T/M₂₀ ≤ 28(1−α₂₀) < 1 ,       n = ⌈T/M₂₀⌉ .
```

This is an exact identity. Enumerating all eligible sets is expensive.

# 17  Three blocks per root suffice for coverage

Theorem 2. One can choose a partition of the 57 branches into three equal blocks at each root so that testing each block separately as B and pooling the results over all roots recovers every existing Petersen copy.

Proof. Choose independent uniform ordered partitions at the roots. Fix a copy and one of its roots. The probability m that its parents all lie in the same block is given below. Otherwise choose the first block containing exactly one parent. Conditional on the three block labels, its other 18 entries are still uniform among the other 54 branches. Apply Theorem 1.

```
m = 3 C(19,3) / C(57,3) = 153/1540 .
Pr(miss at o) ≤ m + (1−m)(1−α₁₉) < 67/500 .
```

Partitions at the ten roots of a single copy are independent. Section 16 gives P≤3250 C(57,3)×28/10. By linearity of expectation

```
E[missed copies] ≤ 266266000 (67/500)^10 < 1/2 .
```

Thus the probability of complete coverage exceeds one half. No independence between copies is required.

# 18  Auditing 72 graphs and 1,956 paths

For each ring length test six graphs. There is one from Section 2, four single-pair graphs and one fully joined graph from Section 7. The program checks every permutation and enumerates neighbour pairs at each vertex to rule out triangles and repeated common neighbours.

Take every vertex as root and order its neighbours. Choose the first of three parents and two of its children. At each later parent, the images of the two children, when present, are their respective unique common neighbours with that parent. Choose two eligible later parents and check the crossed edges.

The six-cycle description of Section 5 proves completeness. Every hit is checked for ten vertices, induced degree three throughout and ten reports, one at each root. Sixty graphs have no copies. Twelve have one each, on precisely the predicted vertices.

Each instance in Section 6 provides 54+55+54 paths excluding other candidates. Only two old branch labels per path are stored. Checking looks up the underlying matching entries again.

# 19  Proof boundaries and the next question

P870.lean checks local forcing in a layered matching model, the crossed six-cycle, pointwise transport, the distinct branches in Lemma 2, and paths and conflicts in the finite records. It checks coefficient comparisons, budgets, integer detection bounds, rounding and the finite table argument for coverage.

The paper supplies the reduction from graph axioms to the layer, the interpretation of polynomials and counting tables, and the sampling and independence arguments. Separate code checks the data and absence of copies. The two theorems have not been formalized end to end from graph axioms.

Partitions may depend on graph and root. Together the blocks expose all matchings. The point of Theorem 2 is that a single block certifies each hit. It gives no guarantee for an arbitrary prescribed partition.

The remaining task is to force one crossing in every possible host. A concrete question is whether the local edits of Section 2 can satisfy the constraints on the same edges after rerooting at adjacent vertices. For the input and earlier methods see Study 868 §21 and Study 869 §§8–14 and 18–21 in this repository.
