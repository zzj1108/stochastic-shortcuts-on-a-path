# Binary rank and five matching tables

*Study 906   ·   Even permutations, covers and conflicts across roots*

Zijia Zhang  ·  2027-01-02  ·  Working paper, not peer reviewed

Research, writing and formalization assisted by ChatGPT.

Assume a degree-57 Moore graph of diameter two. A pentagon has one matching table at each vertex. Study 905 showed that if at least 274 of the 275 rows at an odd pentagon are single 56-cycles, then every row is an odd permutation.

We ask how often this can happen. Compressing the local parity data by the host nonedge matrix gives a vertex cover bound valid under independent switching at all roots.

```
Even rooted triples                E ≥ 43,616
Single 56-cycle triples            S ≤ 95,051,384
Tables with at least one even row  K ≥ 47,288
```

A second argument limits edges between sets of neighbours belonging to just one active root. Neither argument requires the absence of Petersen copies. The bounds allow one odd pentagon with 275 single rows and do not establish positivity of the Petersen count.

# 02   What is counted

The host has 3,250 vertices, no triangles or squares and exactly one common neighbour for each nonadjacent pair. The neighbours of a root v are branches. Each branch has 56 neighbours other than v, called its children. Adjacency matches the child sets of distinct branches perfectly.

A lap through three branch matchings permutes 56 children. Changing the starting branch or direction preserves cycle type. Divide the rooted unordered triples into E even and O odd permutations. A single 56-cycle is odd.

```
Q = E+O = 3,250 × 29,260 = 95,095,000
S ≤ O             T = 3,250 × 1,596 = 5,187,000
```

A table is specified by its root and two branches, hence by a unique nonedge. Each of the other 55 branches supplies one row reading the triple permutation. Every triple enters three tables. Write x for the number of even rows in a table. E here is distinct from the cost surplus of Study 904.

# 03   Recovering a triple from the tables

Work in the binary field with sign bit one for an odd permutation. Mark a table by c=1 if it has an odd number of odd rows, and by zero otherwise. Put u=1+c, the parity of x. At each root use c and u as two adjacency matrices on its 57 branches, both with zero diagonal.

Order the children. Write b for the matching sign bit between two branches and dᵢ for the incident sum of b at i. A triple has sign bit equal to the sum of its three matching bits. Summing over the third branch gives

```
c(i,j) = b(i,j) + dᵢ + dⱼ
even triple  ⇔  u(i,j) + u(j,k) + u(k,i) = 1
```

Each odd triple through a fixed branch contributes twice to its marked degree. All degrees in c are even. Its complement u in the complete graph on 57 vertices also has even degrees. This local property is needed separately from the global matrix equation.

# 04   The matrix identity from pentagons

Let A be the host adjacency matrix. Put the mark at each nonedge into C and zero elsewhere. A pentagon is odd according to the 55-point product of the five exterior matchings in star order. We use the two sign identities of Study 905 §§4–12.

```
Pentagon bit = sum of five table marks
Table mark = sum of bits of its 56 pentagons
```

Fix table (v,ij) and sum over pentagons v,i,a,b,j. The base mark occurs 56 times. The terms at roots i and j each give an even degree. The remaining pairs are (i,b) and (a,j), summing to entry ij of CA+AC. The missing terms through v vanish.

On adjacent pairs the two product entries are local marked degrees. Both terms vanish on the diagonal. Therefore

```
C = AC+CA
```

The input is the five-table sign theorem of Study 905. Arbitrarily assigned local parity tables need not satisfy this identity.

# 05   Rank of the nonedge projection

Write J₀ for the all-ones matrix and M=I+A+J₀ for the nonedge matrix. Count length-two walks over the integers first, then reduce modulo two.

```
A² = 56I−A+J₀        A² = A+J₀   (mod 2)
A³ = A               M² = M      AM = MA = 0
```

Over the reals the constant vector gives eigenvalue 57. On its orthogonal complement the eigenvalues solve t²+t−56=0. Dimension and trace give multiplicities 1,729 and 1,520 for 7 and −8.

After reduction of the integral characteristic polynomial, zero has algebraic multiplicity 1,520. The identity A³=A makes its Jordan blocks simple. If Ay=0 then J₀y=0 by the walk identity, so My=y. Together with AM=0 this yields

```
im M = ker A          rank M = 1,520
```

This rank is over the binary field. Counting nonzero eigenvalues over the reals would give a different answer.

# 06   Independent switching at every root

Extend each local u graph by zero on the other host vertices and add them to obtain U=M+C. Sections 4–5 give MCM=0 and hence MUM=M.

At a root v select any subset of the branches and toggle every pair across the resulting cut. Each triple changes on zero or two pairs, preserving the set of even triples. This is switching.

Let row v of D indicate the selected subset. Column v of A indicates all branches. After arbitrary simultaneous switches the aggregate W satisfies

```
W = U+AD+DᵀA           MWM = M
```

Different roots occupy disjoint nonedge positions. Switching changes edge counts and degrees and may destroy local even degrees. We switch freely for the cover argument and return to the original U for the count of tables containing even rows.

# 07   Factoring through a cover

Take any vertex cover B of W of size p. Assign each edge to one endpoint in B. Let X have the unit columns of the cover vertices. In the corresponding columns of Y record the other endpoints assigned to each vertex. Both matrices have p columns.

```
W = XYᵀ+YXᵀ
F = [XᵀM]       G = [MY  MX]
    [YᵀM]
```

Then GF=M, FM=F and MG=G. The projection FG also has rank 1,520 since each product factors through the other. Its upper right block is XᵀMX, the principal submatrix M[B].

# 08   The complementary projection

On the coefficient space of dimension 2p the maps FG and I+FG are complementary projections. The latter has rank 2p−1,520. The identity has zero upper right block, so the complementary projection still contains M[B]. Thus

```
2p ≥ 1,520 + rank M[B]
```

Counting at most two dimensions per star by itself gives p≥760. The additional term sees adjacency among the cover vertices in the host.

Take a maximum independent set of size a in the host induced on B. Its nonedge submatrix is identity plus all-ones, with rank at least a−1. Restriction cannot raise rank, so

```
a ≤ 2p−1,519
```

To approach 760 the cover would have to contain exceptionally small independent sets for its size. We test this requirement using two-step walk counts in the host.

# 09   Two bounds on induced edges

Select any x vertices. Write b for their indicator and r=Ab for neighbour counts into the set. Let h be its ordered internal edge count, counting each edge twice. Return to integer arithmetic.

```
Σr = 57x      Σbr = h      Σr² = 56x+x²−h
```

The last equality counts two-step walks as in §5. Taking the two shifts r−7b and r+8b gives

```
vector       sum         sum of squares
r−7b         50x         105x+x²−15h
r+8b         65x         120x+x²+15h
```

Cauchy on the 3,250 entries gives

```
65h ≤ 455x+x²           x² ≤ 400x+50h
```

The first inequality controls the minimum degree during successive deletions. The second will constrain the total number of neighbours private to active roots. The two applications use different vertex sets.

# 10   Bounding the size from independence

Choose a vertex of minimum degree d in the remaining set of x vertices. Delete it and its neighbours, leaving y=x−1−d vertices. Any remaining independent set can be extended by the chosen vertex. An independence bound of n+1 therefore drops to n.

Section 9 gives 65d≤455+x. The absence of triangles and squares gives at least d(d−1) distinct vertices in the second layer from this vertex. Thus 1+d²≤x. Using also (d−3)²≥0 gives

```
64x ≤ 65y+520             5d ≤ y+9
```

Set c(0)=0. With t=c(n) define

```
c(n+1) = min(⌊(65t+520)/64⌋, t+1+⌊(t+9)/5⌋)
```

Both expressions are nondecreasing in t. Induction shows that every induced host subgraph of independence number at most n has at most c(n) vertices.

# 11   Every cover needs 793 vertices

If p≤792 then §8 gives a≤65. Two uses of the recurrence give a contradiction.

```
a ≤ 65    ⇒    p ≤ c(65) = 785
p ≤ 785   ⇒    a ≤ 51
a ≤ 51    ⇒    p ≤ c(51) = 536 < 760
```

Thus every vertex cover of the aggregate W after arbitrary local switches uses at least 793 distinct host vertices.

This controls reuse across roots. Suppose each root is covered separately by stars. Taking the union of the centres gives a cover of W even after removing duplicates. A vertex serving as a centre at many roots contributes only once towards the required 793.

We do not assert attainability at 793. The independence bound, the rank of the principal submatrix and the deletion procedure all contain relaxations.

# 12   A minimum representative at each root

At a fixed root take a representative with the least possible number q of edges among all switches. Let e count triples containing an odd number of its edges. These are the even permutations at this root.

A switch at a single vertex cannot decrease q, so all degrees are at most 28. Now fix i and switch by the neighbourhood of i. This isolates i. Two other vertices are adjacent afterwards precisely when they form a counted triple with i.

```
Counted triples through i ≥ q
3e ≥ 57q              e ≥ 19q
```

If q≥163 then e≥3,097, which exceeds 55×56. Taking all but one vertex covers the edges.

At q=162 the estimate gives only 3,078, two short of the same target. Accordingly the sparse case includes 162.

# 13   Each erased star costs at least 55 triples

Suppose q≤162. Choose a vertex of current maximum degree d>0. Delete its incident edges while retaining the vertex. Let t count edges between its neighbours and the remaining nonneighbours, excluding the centre.

Parity changes only on triples with the centre, one neighbour and one nonneighbour. In t of them an even edge count becomes odd. The net decrease in counted triples is

```
Δ = d(56−d)−2t
t ≤ d(d−1)            t ≤ 162−d
```

For 1≤d≤15 the first bound gives Δ≥d(58−3d)≥55. For 16≤d≤28 the second gives Δ≥d(58−d)−324≥348. Both quadratics attain their minimum on the respective intervals at an endpoint.

Degree and edge count never increase. Iterate to the empty graph. The n chosen centres cover every original edge, so e≥55n. Only the auxiliary graph undergoes deletions.

# 14   The global floor on even triples

Use §§12–13 to cover each local graph. The sum of the numbers n of centres is at least the size p of their union. Section 11 gives

```
E ≥ 55 Σn ≥ 55p ≥ 55 × 793 = 43,615
```

One further unit follows from parity. Let U₀ count tables with u=1. By Study 905 §11, the number of unmarked occurrences in the 112 distant positions of a table has parity c. Summing gives 112U₀. Thus the number of marks is even, and U₀ is even too.

Each even triple adds one even row in each of three tables. Hence 3E=Σx has the parity of U₀. We conclude

```
E ≥ 43,616       S ≤ O ≤ 95,051,384
```

The previous floor was 22,746. This removes another 20,870 possible single cycles. An even permutation may still consist entirely of long cycles.

# 15   Neighbours private to an active root

Return to U. Call a root active if it has an even triple. If U(i,j)=1 the common neighbour of i,j must be active since the table has an odd number of even rows. Sections 4–5 imply

```
U+AU+UA = M
```

For nonadjacent i,j this counts the direct bit and both orders of a host edge and a U edge. If i and j have the same sole active neighbour v, both paths are absent by triangle exclusion. Hence U(i,j)=1.

Each side below shows two private neighbours of a root. If both orange edges exist, test the dashed pair in this equation.

# 16   At most one edge between two groups

Restrict to inactive vertices having exactly one active neighbour. Group those belonging to v in X(v). Each group is independent. Suppose two edges join the groups for distinct v and w. They cannot share an endpoint, since two vertices of a group would have their root and another common neighbour, forming a square.

In the diagram let i,a belong to X(v) and j,b to X(w), with edges ib and aj. Vertices i,j cannot be adjacent, since i,a would then share two neighbours. Nor do i,j share an active neighbour. Thus U(i,j)=0.

Every U edge out of i ends in the neighbourhood of v. Only a there can be adjacent to j, and U(i,a)=1. In reverse the sole endpoint is b. Hence

```
(U+AU+UA)ᵢⱼ = 0+1+1 = 0    (mod 2)
Mᵢⱼ = 1
```

This contradiction leaves at most m(m−1) ordered edges inside the union X of the groups for m active roots.

# 17   First and second neighbour counts

Let r count active neighbours at each host vertex. Let n₀,n₁ count the entries equal to zero and one. A vertex with no active neighbours has no U edges. If two such vertices were nonadjacent the left side in §15 would vanish and the right side would be one. These vertices form a clique, so n₀≤2.

Let h count ordered edges within the active set. Applying §9 to the m active vertices gives

```
Σr = 57m            Σr² = 56m+m²−h
```

For 0≤r≤57 use the following inequality, with brackets denoting indicators.

```
r²+114 ≤ 59r+114[r=0]+56[r=1]
```

There is equality at zero and one. From two through 57 use (r−2)(r−57)≤0. Summing gives

```
m²+370,500 ≤ 3,307m+114n₀+56n₁+h
```

# 18   At least 98 active roots

Set x=|X|. Each active vertex contributes at most 57 to the sum of r+56[r=1] over active vertices. Thus h+56(n₁−x)≤57m. This keeps active vertices themselves out of the private groups. Substitute into §17 to obtain

```
56x ≥ m²−3,364m+370,272
```

If m≤97 the right side is smallest at 97, where it is 53,373. Thus x≥954. The lower bound in §9 and the upper bound in §16 imply

```
x(x−400) ≤ 50m(m−1) ≤ 465,600
954 × 554 = 528,516
```

This is impossible. Hence m≥98. The weaker estimate x≥953 suffices inside the formal proof.

An active root has at least one even permutation. Activity requires no transposition and does not ensure distinct Petersen copies at neighbouring roots.

# 19   Which tables contain even rows

At one root group the equal rows of its original u matrix into g classes. The table of two branches has all rows odd exactly when the branches are in the same class.

Indeed all rows odd gives u(i,j)=0. Section 3 then gives u(i,k)=u(j,k) for each remaining k. The converse follows by substitution. The three vertices of an even triple lie in three different classes. Thus g=1 at an inactive root, and 3≤g≤57 at an active root.

Choose one row per class and weight it by the parity of its class size. The sum is the sum of all rows, zero by local even degrees. The coefficients cannot all vanish since 57 is odd. With Uᵥ the original local matrix we obtain

```
rank Uᵥ ≤ g−1
Σ rank Uᵥ ≥ rank U ≥ rank M = 1,520
```

The last line uses rank subadditivity followed by MUM=M. There is no switching in this argument.

# 20   At least 47,288 tables contain even rows

Write the class sizes as 1+tᵢ with nonnegative tᵢ summing to 57−g. The local number Kᵥ of tables containing an even row is the number of cross-class pairs. Using Σtᵢ²≤(Σtᵢ)²,

```
2Kᵥ = 57²−Σ(1+tᵢ)² ≥ (g−1)(114−g)
```

At an active root subtract 55(g−1) to leave (g−1)(59−g). This is at least 112 since subtracting another 112 gives (g−3)(57−g). Sum over all roots to obtain

```
2K ≥ 55 × 1,520 + 112 × 98 = 94,576
K ≥ 47,288
```

A capacity of 55 even rows per table alone would give only K≥2,380 from our floor on E. The improvement uses relations among 1,596 tables at a single root. K includes tables with a positive even number of even rows, so it cannot be identified with the unmarked count.

# 21   Joint upper bounds for five tables

Let Z count odd pentagons and λ sum the single rows in the five tables of one pentagon. Let R count odd pentagons with λ≥274 and J sum λ over all odd pentagons. Tables can be reused by different pentagons.

By Study 905 §10 every pentagon counted by R needs five tables consisting entirely of odd rows. Each such table is marked and hence has an odd number of odd pentagons among its 56 pentagons, at most 55. Thus

```
5R ≤ 55(T−K)            R ≤ 56,536,832
```

Study 905 §§19–20 also gives

```
55U₀ ≤ 111E       J+165E ≤ 3,025T+54U₀
```

At E=43,616 the even number U₀ is at most 88,024. For E≥43,618 substituting U₀≤111E/55 gives a smaller bound already. Therefore

```
J ≤ min(275Z,  15,688,231,656)
```

# 22   The gap to a Petersen copy

Let P count Petersen copies by vertex set. As in Study 904, L counts positions of period at least three in the 55-point turns, with five origins. For each triple track of period at least three count the reversing row names over its three sides together. Sum the largest frequency on each track to obtain H.

Combine Study 904 §21 with §14 here.

```
36H+63L+144S+2,700P ≥ 129,405,276,000
4H+7L+300P ≥ 12,857,541,856
```

The second right side increases by 333,920 over Study 905. A separate strict upper bound on 4H+7L below it would force P≥1. The other inequality involving 1,165L in Study 905 and the bound 3S≤715Z remain in force.

A row of two 28-cycles is even but has no transposition. More even rows alone cannot guarantee Petersen. This cycle type illustrates the limitation of parity. Its realization in the host is not claimed.

# 23   Independent checks

The checker constructs the Petersen and Hoffman–Singleton graphs by adjacency. It solves C=AC+CA on nonedges with separate even marked degrees at each root. The resulting spaces of formal solutions have dimensions zero and 288. These test the algebra and need not give actual matching signs on the smaller graphs.

The program runs 20 and 192 switches with cover factorizations respectively. It checks MWM=M, GF=M, the upper right block of FG and the complementary rank. It also tests row classes, edges between private groups and the exceptions with no active neighbour.

On all 32,768 simple graphs on six named vertices plus 51 isolated vertices, it counts triples directly before and after each star deletion. A separate scan tests the degree bounds through 162 edges.

Keeping the full inequality 1+d²≤x in the deletion recurrence gives an upper bound of 770 vertices at independence budget 65. The linear relaxation in §10 gives 785. Both suffice for the deduction in §11.

# 24   Formal scope and next question

P906.lean has 41 new theorem reports. Recompiling Studies 904 and 905 and their connecting file gives 158 in total. Sections 7–11 use explicit laws for binary matrices and rank. The conflict in §16 uses an adjacency relation, short-cycle exclusion and local path parity.

Several inputs are established in writing. They include geometric inputs to the sign theorem, the initial projection rank, constructing the blocks from an edge assignment, realizing local switching and deletion records and identifying all counts in the same census. See README.md for the verification map.

One next question concerns simultaneous choices of star centres in sparse configurations. Either endpoint of an isolated edge can be its centre. The principal rank constraint in §8 must hold after every choice. Compatibility across the choices may give more information than a single cover.

We do not establish equality in the bounds or decide existence of a degree-57 Moore graph.
