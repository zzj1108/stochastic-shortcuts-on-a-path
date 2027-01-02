# Five matching tables at one pentagon

*Study 905   ·   Far vertices, signs and single 56-cycles*

Zijia Zhang  ·  2027-01-02  ·  Working paper, not peer reviewed

Research, writing and formalization assisted by ChatGPT.

Assume a degree-57 Moore graph of diameter two. Let Z count pentagons with an odd turn on 55 labels. Let S count rooted branch triples whose permutation is a single 56-cycle. A pentagon gives five tables, each with 55 rows.

Using five projections of the same far vertices, we prove that the total number of odd rows in these tables has the parity of the turn. Accounting for reuse across pentagons gives

```
3S ≤ 715Z          S ≤ 95,072,254
```

The coefficient in Study 904 was 815. Counting single rows in all five tables of each odd pentagon with repetitions gives at most 15,689,400,726 incidences.

The bounds still allow one odd pentagon to have 55 single rows in every table. Positivity of the Petersen count remains open.

# 02   Three different counts

The graph has 3,250 vertices and no triangles or squares. Distinct nonadjacent vertices have one common neighbour. Call the 57 neighbours of a root v its branches. The other 56 neighbours of a branch are its children. Adjacency matches the children of different branches perfectly.

Compose three matchings back to the starting branch. The cycle type is independent of origin and direction. Let O count rooted unordered triples with odd permutation. A 56-cycle is odd, so S ≤ O.

```
Q = 3,250 × 29,260 = 95,095,000
T = 3,250 × 1,596 = 5,187,000
N = 56T/5 = 58,094,400
```

Q counts triples, T rooted branch pairs and N pentagons. Each triple enters three tables, each table 56 pentagons. S counts triples without repetition. The local count uses just the five tables at one pentagon. J adds local counts over odd pentagons only. One triple can occur up to 168 times in J.

# 03   Rows and labels

A table is a rooted pair (v, AB). Identify the 56 children on either side by the direct matching. Each other branch C gives a row, going from A through C to B and reading off the label. This reads the triple permutation.

Endpoints with different labels are nonadjacent and have a unique meeting. Each directed nonloop arc therefore has one owner. A label a also specifies the pentagon

```
v, A, child a of A, child a of B, B
```

The turn at a sends C to D when the arc from a to b in C is reversed from b to a in D. Arc uniqueness makes this a permutation. It is also the exterior matching product in star order, as in Study 903 §5.

Write o for odd rows in the table, x for even rows and s for rows consisting of one 56-cycle. There are z odd pentagons in the table, always using the sign of the turn on 55 labels.

# 04   Marking a table

Signs are bits, one for odd, added modulo two. Mark a table if o is odd and write c for its mark. Advance once in each row, then turn at the arrival label. This reverses every arc. Reversal consists of 1,540 transpositions, so the sums of row and turn signs agree.

```
c = o mod 2 = z mod 2         x+o = 55
```

At each root the marks form a simple graph on 57 branches. Every marked degree is even since an odd triple through a branch contributes twice there.

Order the children in each branch, write b(AB) for the sign of the matching, and let d(A) sum matching signs incident to A. Summing over the 55 third branches gives

```
c(AB) = b(AB)+d(A)+d(B)     mod 2
```

The d terms cancel around any triple. Thus a triple is odd exactly when it contains an odd number of marked pairs. This is the recovery identity of Study 904 §5.

# 05   The same 2,970 far vertices

Index the pentagon vertices vᵢ in perimeter order, modulo five. The sets Aᵢ of their 55 outside neighbours are disjoint. Consecutive sets have no edges between them. Sets two steps apart are perfectly matched. Both facts follow from uniqueness of short paths.

```
Dᵢ  goes from Aᵢ₋₁ to Aᵢ₊₁
δᵢ  is its sign bit
ε   is the sign bit of the pentagon turn
```

Order each alphabet once. The five Dᵢ in step-two order compose to the turn, so ε is the sum of the five δᵢ modulo two. Changing roots conjugates or inverts the product.

There are 3,250−5−275=2,970 far vertices left. Each has a unique neighbour in each set, given by its two-step path to the corresponding pentagon vertex. Label it with its five neighbours. Any two coordinates separate all far vertices, since a repeated pair gives a square.

# 06   A missing matching in each array

Array i has coordinates Aᵢ₋₁ and Aᵢ. Place each far vertex in the cell given by its coordinates. An exterior point has one neighbour on the pentagon, two neighbours by star matchings, and 54 far neighbours. Each row and column misses one cell. Call the missing matching Gᵢ.

Two reverse star steps take Aᵢ₋₁ to Aᵢ. The two endpoints already share an exterior neighbour, so cannot share a far vertex. This accounts for all 55 holes.

```
Gᵢ = Dᵢ₊₁⁻¹ ∘ Dᵢ₋₂⁻¹
```

Transition i sends each occupied cell to the same far vertex in the next array. Send each hole (x,y) to the hole (y,Gᵢ₊₁(y)), keeping the shared coordinate.

Each array is a projection onto two coordinates. The matching table in §3 has 55 rows of 56 labels each. Here an array has 55 rows of 55 cells each.

# 07   The sign after five steps

Order each array lexicographically with the fixed orders on its coordinates. Let πᵢ be transition i. Their product fixes the 2,970 occupied cells individually. On the 55 holes the first coordinate reads the five-step product of the Gᵢ.

Each inverse star matching occurs twice in those five factors. Even if the maps do not commute, multiplying their signs gives a positive sign. Therefore

```
Σ sign(πᵢ) = 0     mod 2
```

Only even parity on the holes is needed. The product there may move labels. Treating occupied cells as the entire array would omit this sign.

The smaller arrays below illustrate a transition. The dark cell tracks one far vertex and the outlines show holes. The second coordinate becomes the first.

# 08   Inserting the 56th label

Fix y in Aᵢ, a row of table i. The 54 far vertices at y give a partial bijection from Aᵢ₋₁ to Aᵢ₊₁ in the neighbouring arrays. Complete it to Fᵧ on 55 letters by sending the missing input l=Gᵢ⁻¹(y) to the missing output r=Gᵢ₊₁(y).

The two branches also have one pentagon child each, vᵢ₋₂ and vᵢ₊₂. They match directly, so use the same extra label for both. Via y, input l passes through the neighbour of y in Aᵢ₊₂ to the extra output. The extra input passes through the neighbour of y in Aᵢ₋₂ to r. These are precisely the holes of §6.

After identifying the sides by Dᵢ, the true row inserts one label into an arrow of Dᵢ⁻¹ ∘ Fᵧ. Its cycle count stays the same and its sign flips. A single 56-cycle corresponds exactly to a single 55-cycle in the completion.

# 09   Sign identity for the five tables

Transition πᵢ first swaps coordinates, then applies Fᵧ in each of 55 blocks indexed by y. Swapping coordinates of size 55 makes 1,485 transpositions. By §8 the sign bit of each Fᵧ equals the bit of its true row plus one plus δᵢ. Write cᵢ for the corresponding table mark.

```
sign(πᵢ) = 1,485 + cᵢ + 55 + 55δᵢ
         = cᵢ + δᵢ                    mod 2
```

Summing over the five transitions and using §7 proves the joint identity below. Write k for the number of marks among the five tables.

```
ε = k mod 2
```

The diagonal sign sum of Study 359 uses whole neighbourhoods of size 57. It equals 1+ε as explained in Study 406 §4. We use ε throughout. Adopting the older full-neighbourhood convention would interchange the two parity classes.

# 10   Local capacity at an odd pentagon

A marked table has at most 55 single rows. An unmarked table has at most 54 since it has an even number of odd rows. Let λ sum the single rows of the five tables at a pentagon. Pointwise we obtain

```
ε = 1        k = 1       k = 3       k = 5
λ ≤           271         273         275
```

If ε=1 and λ ≥ 274, every table is marked. Each contains at least 54 single rows and an odd number of odd rows, so all 275 permutations are odd. A split row, if present, has at least three cycles.

In any such table (v,AB) choose a third branch C. Section 4 makes 1+c(AC)+c(BC) odd, so the two marks agree. Thus A and B are adjacent in the mark graph and have identical neighbours apart from each other. Failure at even one table caps λ at 273 for an odd pentagon.

An even pentagon allows odd-row counts 54,55,55,55,55 at the level of parity alone.

# 11   Looking two steps away

Fix table (v,AB) with 56 pentagons written v,A,a,b,B. Sum §9 over them. The left side gives z. The base mark occurs 56 times. At neighbouring roots A and B the contributions are the degrees of v in the respective mark graphs, both even by §4.

Two tables remain at roots a and b, two perimeter steps from v. Complementing both bits keeps the parity. Let f count the unmarked occurrences in these 112 positions. Then

```
f mod 2 = z mod 2 = c
```

Let B₀ and U count marked and unmarked tables globally. Each unmarked table in turn supplies 112 positions by symmetry of this relation with multiplicities. Hence

```
B₀ ≤ 112U         B₀ = 112U     mod 2
B₀ + U = 5,187,000             U ≥ 45,904
```

The final rounding uses evenness of U. This already rules out simultaneous marking of every table.

# 12   A constraint on the earlier sign equations

Each table corresponds to a nonadjacent pair with the root as its common neighbour. Let C be the symmetric matrix of marks with zero diagonal and zero entries on edges. Write A for host adjacency. Work over the field of two elements.

In the notation v,i,a,b,j, the two distant pairs are (i,b) and (a,j). Summing their marks over the pentagons gives the entry of CA+AC on the nonedge (i,j). On adjacent pairs the product entries are marked degrees, hence zero. The diagonal vanishes too. Therefore

```
C = AC+CA
```

Study 365 decomposes formal markings into two parts. The parameter of the first part is C+AC+CA. The five-table identity forces this parameter to vanish for genuine matchings. In particular, if all rooted triples are even then all 55-point turns are even.

This necessary condition does not establish realizability. The matrix interpretation is separate from the formal numerical bounds.

# 13   Counting repeated marked positions

Let I count marked positions on odd pentagons and K ordered pairs of distinct marked positions on all pentagons. A table occurs 56 times. In a marked table z is odd, hence between one and 55. Thus

```
Σ k = 56B₀        B₀ ≤ I ≤ 5Z        I ≤ 55B₀
K = Σ k(k−1)
```

Use the parity of ε to check each pentagon separately.

```
k                 0    1    2    3    4    5
k(k−1)            0    0    2    6   12   20
k+6kε−15ε         0   −8    2    6    4   20
```

Summing the last line gives

```
K ≥ 56B₀+6I−15Z ≥ 62B₀−15Z
```

Many marked tables with few odd pentagons require frequent encounters between marked positions elsewhere. We next bound the two possible types of encounter.

# 14   Capacity for adjacent roots

For an oriented host edge vu let d(v,u) be the degree of branch u in the mark graph at v. Define

```
Σ d(v,u) = 2B₀             D = Σ d(v,u)²
```

Separate K into K₁ for adjacent roots and K₂ for roots two steps apart. At an undirected edge vu choose a marked table containing u at v and one containing v at u. Their other branches are nonadjacent, since otherwise there is a square. Their unique common neighbour completes a pentagon.

Conversely the pentagon and adjacent marks recover the choices. There are two orders. Thus

```
K₁ = Σ 2d(v,u)d(u,v) ≤ D
```

Here the sum is over undirected edges. The last step uses the nonnegative square of a degree difference. Counting only how many roots occur would lose these degree products.

# 15   The edge seen by two distant marks

Fix an intervening pentagon vertex w. Its 3,192 vertices at distance two split into 57 groups of size 56. For such a vertex x let v be the common neighbour of w and x. Select x exactly when table (v,wx) is marked.

Write B for the selected set, m for its size and D′ for the sum of squares of the 57 group counts d(v,w).

The two marks at v,u in the pentagon w,v,x,y,u correspond precisely to an edge xy inside B. Conversely such an edge joins different groups and the parents recover the unique pentagon. Write a for the number of ordered edges inside B, keeping both directions.

```
K₂ = Σ a          Σ m = 2B₀          Σ D′ = D
```

All sums are over w. The intersections in the 57 groups must come from selections on the same second sphere.

# 16   A second moment from two-step walks

For each vertex t of this second sphere let rₜ count its neighbours in B and bₜ indicate membership in B. Each vertex has 56 neighbours within the sphere. Hence

```
Σ rₜ = 56m           Σ rₜ bₜ = a
Σ rₜ² = 56m + m² − D′ − a
```

Walks with equal endpoints contribute 56m. There are m²−D′ ordered pairs in different groups. Of these, a are adjacent with no common neighbour. The others have a unique common neighbour, necessarily in the second sphere. Two distinct points in one group already share their parent.

Set yₜ = rₜ−7bₜ and expand.

```
Σ yₜ = 49m         Σ yₜ² = 105m + m² − D′ − 15a
```

The coefficient seven produces 15a in the square sum. We can now use Cauchy directly on lists of integers.

# 17   Combining the two types of overlap

Apply Cauchy to the 3,192 values yₜ and separately to the 57 group counts.

```
2,401m² ≤ 3,192(105m + m² − D′ − 15a)
m² ≤ 57D′
```

Moving terms leaves coefficient 791 on m² on the right, so we may substitute the second inequality. Cancel common factors and sum over the intervening vertex.

```
8a ≤ 56m + 7D′
8K₂ ≤ 112B₀ + 7D
8K ≤ 112B₀ + 15D
```

The last line uses 8K₁ ≤ 8D from §14. Comparing with the lower bound of §13 gives

```
384B₀ ≤ 15D + 120Z
```

At B₀=5Z this forces D ≥ 24B₀. Evenness of the marked degrees by itself gives only D ≥ 4B₀.

# 18   From 815 to 715 without repetition

Let j count marked sides of one rooted triple. For j=0,1,2,3 we have

```
3(j mod 2) + j(j−1) ≤ 3j
```

The first term identifies the odd triples by §4. The second counts ordered pairs of incident marked edges. Summing it over all roots gives D−2B₀. Each marked table belongs to 55 triples. Thus

```
3S ≤ 3O ≤ 167B₀ − D
```

Substitute §17 and then B₀ ≤ 5Z to get

```
45O ≤ 2,121B₀ + 120Z ≤ 10,725Z
3S ≤ 3O ≤ 715Z
```

The earlier coefficient in Study 904 was 815. The counts S and O use each rooted triple once. Dividing 715 by three does not give a pointwise cap of 238 at an odd pentagon.

# 19   At least 22,746 even triples

Put E = Q−O. Among the four faces on four branches an even number are even permutations. Each marked pair occurs twice in the four faces. Starting from an even triple, each fourth branch therefore produces at least one more even face.

The counts of even rows in the three tables of an even triple sum to at least 3+54. Sum over even triples. A table contributes x², giving

```
57E ≤ Σ x²          Σ x = 3E
```

For 1 ≤ x ≤ 55 use (x−1)(x−55) ≤ 0. Including x=0 we obtain

```
x² + 55(x mod 2) ≤ 56x
55U ≤ 111E
```

A table is unmarked exactly when x is odd. Section 11 now gives

```
E ≥ 22,746           S ≤ O ≤ 95,072,254
```

This is an absolute bound among all 95,095,000 triples. The guaranteed excluded fraction is about 0.024%.

# 20   Bounds with repeated incidences

Let R count odd pentagons with λ at least 274. Each uses five marked positions. Section 13 gives

```
5R ≤ I ≤ 55B₀       R ≤ 56,552,056
```

Now take J, the sum of λ over odd pentagons. Counting by tables gives Σ zs. For a marked table z ≤ 55, so zs ≤ 55(55−x). An unmarked table has z ≤ 56 and x ≥ 1. Combining these gives

```
zs+55x ≤ 3,025+54(x mod 2)
J ≤ 3,025T − 165E + 54U
```

Use 55U ≤ 111E from §19. At E equal to 22,746 or 22,747 use U at most 45,904 or 45,907 respectively, with evenness in the first case. For E at least 22,748 substitute the ratio directly. In all cases

```
J ≤ min(275Z, 15,689,400,726)
```

This controls the sum over odd pentagons. For small Z the first bound can still be stronger.

# 21   Returning to the Petersen count

Let P count Petersen copies by vertex set. Let L count turn labels of period at least three with five origins. A cycle of period k≥3 on a triple gives an open track. For each such track count the frequencies of reversing row names across all three sides together. H sums the maxima over tracks.

Use the two results of Study 904 §§4 and 21 with L₀ equal to 871,416,000.

```
10Z + L₀ ≤ L + 300P
36H + 63L + 144S + 2,700P ≥ 129,405,276,000
```

Section 18 gives 144S ≤ 3,432(L−L₀+300P). Substitute this upper bound on the left of the second line and divide by three. Independently substitute the absolute cap of §19 and divide by nine.

```
12H + 1,165L + 344,100P ≥ 1,040,034,996,000
4H + 7L + 300P ≥ 12,857,207,936
```

Neither inequality presupposes P=0 or equality at a particular value of L.

# 22   Where the estimate improves

Suppose P=0 and put Δ=L−L₀, which is nonnegative. Eliminating S in Study 904 and using the first inequality in §21 here give, respectively,

```
904     H ≥ 2,069,613,000 − 1,325Δ/12
905     H ≥ 2,069,613,000 − 1,165Δ/12
```

At Δ=0 the bounds agree. At Δ=1,200,000 the lower bound rises from 1,937,113,000 to 1,953,113,000. At the same value the second estimate in Study 903 gives 1,948,436,667 after rounding up. This example compares inequalities only and does not assert feasibility of these parameters.

At larger Δ the lines of Study 903 decrease more slowly. Retain all applicable bounds. Either strict upper bound below would imply P ≥ 1.

```
12H+1,165L < 1,040,034,996,000
or  4H+7L < 12,857,207,936
```

We have not proved either strict inequality.

# 23   Reconstructing the small graphs

The independent script constructs all 12 pentagons in the Petersen graph and all 1,260 in the Hoffman–Singleton graph from adjacency. It compares each spliced projection with the permutation obtained from direct matchings. It also checks the five-step product cell by cell.

For odd alphabet size n the formula in §9 becomes

```
k = ε + 1 + n(n−1)/2      mod 2
```

At n equal to 1 or 5 the correction is one, while at n=55 it vanishes. Both small graphs give ε=0 and k=5 throughout, detecting omission of the correction.

The script also checks an affine array of order 55. A further 32 random choices of reference maps test sign arithmetic in both parities only. They need not respect the diagonal holes. The checks include 32,768 small root markings, 1,024 near-full profiles and 45,472 table counts. These tests cannot replace a proof in the hypothetical graph.

# 24   Scope and remaining problem

This study has 41 main theorems and three linking theorems. The 73 theorems of Study 904 are recompiled unchanged. The link calls the earlier results and requires agreement of the two records on single cycles and odd pentagons.

Lean derives the sign arithmetic, distance-two propagation, second-moment bounds, four-branch counts and numerical conclusions from explicit records. The graph-to-record construction is written. It includes multiplication of matching signs, the induced maps on holes, double counts of the two types of overlap and graph inputs of Study 904. Formalization from the bare graph axioms is incomplete.

The most constrained local case is §10. Each pair of branches has identical outside adjacencies in its own mark graph. The same far vertices must also yield nearly all single 55-cycles in five directions simultaneously. Excluding this arrangement remains open.

See README.md for commands and the theorem map.
