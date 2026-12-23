# 609　Quadratic inequalities on twenty-five cells and separation of colourings

Zijia Zhang　·　2026-12-23　·　Working paper, not peer reviewed. Directed by the author with research, proof and writing assistance from ChatGPT.

### Assignments, orbits and local exceptions at a fixed pentagon

> **Fix a pentagon in a hypothetical degree-57 Moore graph. Consider two balanced five-colourings constant along rim edges. If their monochromatic far counts sum to at least 1001, they agree up to a unique relabelling. If no complete colour class is shared, the sum is at most 998.**

Row costs and mixed moments on all twenty-five cells leave five matrix classes after assignment screening. Two integer vectors exclude them. For a two-row exchange, seven-cell inequalities combined with a congruence within one colouring rule out the total 1001. At total 1000 inequivalent assignments have monochromatic far sets differing on an even number of vertices between 60 and 100, excluding 98.

### Scope of the result

At least 501 monochromatic far vertices on each side suffice. Both colourings refer to the same pentagon. The value 1000 is a remaining boundary. No graph attaining it is constructed.

### Proof and verification

Sections 09–12 handle three and four split rows, and Sections 19–39 handle five, using written proofs and integer enumeration. Lean verifies the two-row bound of 1000 and several equality conditions. Section 51 details the coverage.

## 01   Why two nearly uniform distributions cannot both be cheap

When positions of an old colour i are distributed among new colours, an analysis of that row can choose a favourable multiplicity distribution. Analysing each new colour in reverse allows another choice. The most even row, 22223, has price only 1000 in the row relaxation. Place a 3 on the support of a permutation matrix and a 2 elsewhere. Every row and column now has the least possible price.

The ten prices force total loss only 84. Yet a far vertex has just five positions. If an old colour occupies three positions in one cell and two in another, the other four old colours must be absent at that vertex. A sum of separate cell bounds has left many relevant mixed moments unused.

For the array just described, the first assignment bound in this paper gives loss at least 125. On another, less even array the same method gives only 78. One must identify where to change the coefficients and certify that the list requiring a change is exhaustive.

## 02   Objects counted and the main assertion

Let G be a simple undirected graph on 3250 vertices with adjacency matrix A, degree 57 at each vertex and the following identity. Here I is the identity and J is all ones. All assertions are conditional on these assumptions.

    A²+A=56I+J .

Fix a pentagon C. Let R consist of the external vertices adjacent to C, and let F be the remaining vertices outside C. Group R according to the cycle neighbour. An admissible colouring partitions R into five classes, each containing eleven points of each group. Both ends of every edge inside R have the same colour. The two colourings must refer to the same C.

Let M count far vertices whose five rim neighbours have one colour in the first assignment. Write M′ for the corresponding count in the second. Equivalence means there is a permutation of the colour names matching every rim class of the first colouring to one of the second. Such a permutation is unique since the classes are nonempty and disjoint.

We prove M+M′≤1000 in the inequivalent case and describe the only possible changes once the total reaches 999. A rim class determines its block of monochromatic far vertices, so the same permutation also matches those blocks in the equivalent case.

## 03   Five positions at a far vertex

Two distinct adjacent vertices have no common neighbour, and nonadjacent ones have exactly one. This excludes triangles and quadrangles, and no external vertex is adjacent to two cycle vertices. Each group has 55 members. We also use set names for indicator vectors and 1 for the all-ones vector.

    AC=2C+R ,    AR=50C−3R+5·1 .

Multiply the first identity by A and eliminate the square to obtain the second. Its value is two on R and five on F. The induced rim graph is consequently a union of cycles, each rim vertex has 54 neighbours in F, and the far region has 2970 vertices.

The unique two-step path to each cycle vertex gives one position per group. Most local tests below remember only multiplicities among the five positions. Forgetting order enlarges the set to be tested. A lower bound valid for all those multiplicities remains valid in the graph.

## 04   Stable sets and integer widths

Call a union of connected components of the induced rim graph stable. Take a stable set U of size N, with cᵢ vertices in group i. On the rim the number of neighbours in U equals 2U. Apply the graph identity to U and evaluate at the ith cycle vertex, with cyclic indices.

    3cᵢ+cᵢ₋₁+cᵢ₊₁=N .

Put dᵢ=cᵢ−N/5. At an index of maximum absolute value b we obtain 3b≤2b, so all deviations vanish. Thus N/5 is an integer, called the width. Intersections and unions remain stable, and widths add for disjoint sets.

Write Wᵢ and W′ⱼ for the two systems of rim classes. Cell a=(i,j) denotes Uₐ=Wᵢ∩W′ⱼ and has width vₐ. Every row and column sums to eleven. A row contains eleven precisely when the corresponding classes coincide. Then the rest of that column vanishes.

## 05   The split count and its consequences

Delete every row containing an eleven and the matching column. Denote the remaining order by h. The surviving rows and columns are called split. Deleted columns have zero entries on the surviving rows, so the residual square matrix has the same prescribed margins. The case h=1 is impossible, since a single remaining entry would have to be eleven. The case h=0 is exactly equivalence.

At h=2 place the largest entry in the upper left. The margins determine all three other entries. Writing m=11−d, the two diagonal widths are m and the other two are d, with 1≤d≤5. At h=3 or 4 each split row and column has at most h positive entries.

The case h=5 means no complete classes coincide. It still allows empty intersections. We keep all zero entries. Requiring all 25 cells to be occupied at the outset would discard three of the residual types in our last test.

## 06   Ordered position pairs

Let U be stable of width w and let u(x) count neighbours in U at the far vertex x. Write φ(t)=t(t−1). Counting edges from the rim gives the first identity. The second comes from the squared norm of the adjacency image.

    Σₓ u(x)=270w ,      Σₓ φ(u(x))=20φ(w) .

The full squared norm is 56·5w+25w²−10w. The cycle contributes 5w² and the rim contributes 20w. Subtract these terms and the first moment. For two distinct cells apply the identity to their disjoint union, and subtract both internal contributions.

    Σₓ uₐ(x)(uᵦ(x)−[a=b]) = 20vₐ(vᵦ−[a=b]) .

Brackets denote an indicator. Each order is counted separately. When two distinct cells belong to a common coefficient class under interchange, both ordered contributions must still be included.

## 07   Vertex cost and normalization

For the cell multiplicities u at one far vertex write rᵢ and sⱼ for row and column sums. Let f equal φ from zero through four, and put f(5)=0. Let Pᵢ be the block of far vertices with rᵢ=5. Apply the moment formula at width eleven and remove monochromatic contributions to obtain

    Σₓ f(rᵢ(x))=2200−20|Pᵢ|=20δᵢ ,    δᵢ=110−|Pᵢ| .

Every δᵢ is nonnegative. Disjointness of the five blocks gives D=Σδᵢ=550−M, with D′ defined on the other side. Put L=D+D′.

    g(u)=Σᵢ f(rᵢ)+Σⱼ f(sⱼ) ,     Σₓ g(u(x))=20L ,     L=1100−M−M′ .

The factors of twenty have the same origin. A certificate compares a quadratic form with g at each vertex. After summation both sides have a factor of twenty, cancelled just once. Normalizing earlier would require the same change to the exceptional terms.

## 08   Triple capacity and equality at fifteen

At each selected neighbour of the far vertex in a stable set U, take the centre and its two rim neighbours. All three lie in U. Intersecting triples would make the centres adjacent or give them a common rim neighbour, producing a triangle or quadrangle. Hence 3u≤5w.

At width three, if u=5, the triples cover all fifteen points. On each component every three consecutive vertices contain one centre. Subtracting consecutive equations shows that three steps from a centre one encounters another. Two such far vertices sharing a centre would share the centre three steps away as well. These centres are distinct, contradicting the absence of quadrangles.

At most three such far vertices can occur. Let c(w) bound the number of all-five vertices in a single cell. Use the factorial moment directly at larger widths.

    c(0)=c(1)=c(2)=0 ,    c(3)=3 ,    c(w)=w(w−1)  (w≥4) .

## 09   Necessary conditions from a single row

For now write v for the five widths in a row, u for the five multiplicities and r for their sum. Set λ=5 at width two, λ=15 at width three and λ=6 otherwise. Compute the directed charge

    G(v,u)=6f(r)+(2[r=5]−1)Σⱼ λ(vⱼ)f(uⱼ) .

Sum the charges of all old rows and all new columns. In a cell the coefficients of the two adjustments sum to 2λ([rᵢ=5]+[sⱼ=5]−1). This is nonpositive unless both sums are five. In that event the cell itself has multiplicity five and the factor f vanishes.

Let K(v) be a certified lower bound on the sum of G over the far vertices for that row. An unsplit row has G identically zero and receives K=0. Denote the sums of row and column prices by R₀ and S₀. Then

    R₀+S₀ ≤ 6Σₓ g(u(x)) = 120L .

There is no pointwise nonnegativity assumption on G. A double in a width-three cell with no other positions of its row gives G equal to −18.

## 10   Row certificates independent of optimality

Sort the widths in increasing order, with indices zero through four. For a given five-tuple choose fifteen rational numbers yᵢⱼ with i≤j and put

    Bᵧ(u)=Σᵢ≤ⱼ yᵢⱼ uᵢ(uⱼ−[i=j]) .

Here distinct coordinates occur once per pair because the coefficients absorb the symmetric term. Check all nonnegative integer vectors u with sum at most five satisfying the individual triple capacities. If Bᵧ(u)≤G(v,u) for every such vector, the moment identities in Section 06 make K(v)=20Bᵧ(v) admissible.

All coefficient denominators in Appendix A divide 42. Clearing this factor requires only integer arithmetic. The coefficients were obtained through rational linear programs. The proof needs only dual feasibility. A better choice discovered later would leave all present exclusions valid.

## 11   A calculation for the even profile

For v=22223 use coefficient one on the first four diagonal positions, −8 between any two of the first four coordinates, 12 for a pair involving the last and an earlier coordinate, and −9 on the last diagonal. Substitution yields

    Bᵧ(v)=4·2−8·6·4+12·4·6−9·6=50 .

Thus K=1000. At u=11111 the first four coordinates contribute −48 between them, while the cross terms with the last coordinate give 48. The charge G is also zero. At u=00002 one obtains Bᵧ=−18 and G=12−30=−18. A third tight example is u=20000, where both expressions equal two.

This profile has 222 admissible vectors of mass two through five, of which 86 are tight. The least positive slack after multiplication by 42 is 840. The second verifier also enumerates zero and the admissible unit vectors so the convention of omitting these rows plays no role.

## 12   The role of support size

There are 36 nondecreasing five-tuples of nonnegative integers summing to eleven once the tuple containing eleven is excluded. With b an upper bound on the number of positive entries, minimize the listed price over the corresponding part of Appendix A. Each split row or column has support at most h.

       h   K min   2h·K min   L ≥

       2   2400   9600   80

       3   2400   14400   120

       4   1800   14400   120

       5   1000   10000   84

Take the ceiling only after summing the prices in both directions. Rounding each row separately after dividing by 120 is unwarranted. A row price need not be a multiple of 120.

The three-row and four-row cases require no principal search. In the two-row case all nonzero cells, including the unsplit part, fit into one seven-cell model.

## 13   Two scales for a four-cell exchange

Denote the multiplicities on the two diagonals of the residual square by x,y and p,q. The first pair has width m and the second width d. Let a,b,c count the three common classes. The seven entries sum to five.

    g₀=f(x+p)+f(y+q)+f(x+q)+f(y+p) ,     g=g₀+2(f(a)+f(b)+f(c)) .

The four active multiplicities of total at most five obey the following inequality. If the four colour sums are below five, expand f directly. Otherwise interchange the two classes simultaneously or transpose the table so that x+p=5. Set y=q=0, leaving the six possible values of x.

    4g₀ ≥ 8(x+y)(p+q)−8(φ(p)+φ(q)) .

Summation gives L≥8md−4φ(d). For d equal to 2, 3, 4, 5 the right side is 136, 168, 176, 160, respectively, all above 101. At width one it gives only 80 and we retain a,b,c.

## 14   A rational bound for exchange width one

At width one, p and q are zero or one. Scale the coefficients of Section 31 in Study 607 by eighteen to obtain a division-free inequality.

    18g ≥ 180−100(x+y)−140(p+q)+16(φ(x)+φ(y))

    +20xy+40pq+96(x+y)(p+q)−9(φ(a)+φ(b)+φ(c)) .

Fix p,q, enumerate x,y,a,b, and set c to the residual, rejecting negative values. This gives 126+2·70+35=301 ordered vectors, with no use of symmetry between the two active colours.

Summing on the far region gives successive terms 180·2970, −100·5400, −140·540, 16·3600, 20·2000, 40·20, 96·800 and −9·6600. Their sum is 34800, while the left side is 360L.

    L ≥ 290/3 ,     L ∈ ℤ ,     L ≥ 97 .

## 15   Why totals above one thousand need exceptional rows

Keep d=1. Put t=x+y+p+q and s=p+q. Introduce the following slack. It may be negative on some rows, which identifies where additional information is needed.

    H=3g−2t(5−t)−(14t−34)s+12xy .

The active union has width 22, giving Σt=5940 and Σφ(t)=9240. The two small cells together have width two, with Σs=540 and Σφ(s)=40. Therefore Σts=800+540+40=1380.

    ΣH =60L−2(4·5940−9240)−14·1380+34·540+12·2000 =60(L−100) .

If L<100, negative slack must occur. A geometric exclusion of all such patterns would bring the total count in this branch down to 1000 or less. This implication needs a complete list of exceptions.

## 16   A complete list of negative slacks

Evaluate H on the 301 ordered vectors of Section 14. Sort x,y in increasing order and a,b,c in decreasing order. Negative values occur only in the following four cases. The magnitude in the fourth case is one quarter of that in the first three.

       x y   p q   a b c   t   g   H

       0 1   1 1   1 1 0   3   4   −16

       0 2   1 1   1 0 0   4   12   −16

       1 1   1 1   1 0 0   4   8   −16

       0 1   1 1   2 0 0   3   8   −4

A short independent check is possible. Partition n=5−t into at most three positive parts and pad with zeros. For n from zero through five the least sum of f over those parts is 0, 0, 0, 0, 2, 0, respectively. For each t let s range from zero to min(2,t) and x from zero to ⌊(t−s)/2⌋.

Set y=t−s−x. At s=1 the order of p,q leaves g unchanged. For negative minima restore the other partitions. Only t=3 has a further possibility, the partition 200 of n=2.

## 17   Obstructions among twenty common incidences

Let N₁ count the first three negative types and N₂ the fourth. All require p=q=1. Both cells have width one, so the mixed moment Σpq=20 supplies exactly twenty far vertices that could serve as exceptions.

    4N₁+N₂ ≥ 15(100−L) ,       N₁+N₂ ≤ 20 .

Before the refinements below, if M+M′ equals 1001, 1002 or 1003, at least 4, 8 or 12 of those twenty vertices, respectively, have negative slack. For a total of 1003, using N₂≤20−N₁ also gives 3N₁≥25, so at least nine are among the first three types.

Each small cell has five rim vertices. A stable set consists of cycles of length at least five, so two entire five-vertex components are exchanged. The twenty far vertices correspond to all pairs from distinct groups between those components.

## 18   Exclusion when all common classes are saturated

Suppose all three common classes have monochromatic blocks of size 110. For one such class let a denote its multiplicity. Section 07 gives Σf(a)=0, so a takes only the values zero, one and five. Since Σa=2970, exactly 2420 far vertices have a=1. The same holds for the other two colours.

For two common colours, Σab=20·121=2420. A positive product requires a=b=1. The two sets of size 2420 have intersection 2420, so they coincide. The third colour gives the same set.

Thus apart from rows monochromatic in one of the common classes, the triple must be 111 or 000. All four negative patterns are impossible, giving L≥100. Contrapositively, a nontrivial exchange with total above 1000 must leave a monochromatic block of size below 110 in at least one common class.

## 19   Transferring quadratic forms to the whole graph

Turn now to h=5. Number cells by a=5i+j with indices from zero through four. For any real matrix T of order 25 define a quadratic expression. Its input can be the multiplicities at a far vertex or the entire width table.

    Wₜ(z)=Σₐ,ᵦ Tₐᵦ zₐ(zᵦ−[a=b]) ,    Σₓ Wₜ(u(x))=20Wₜ(v) .

The second identity follows by applying Section 06 to all 625 entries. Suppose Wₜ(u)≤k·g(u) on every nonnegative integer table of mass five, where k>0. Then Wₜ(v)≤kL. Coefficients may be negative. The direction of the pointwise comparison is what matters.

Our first coefficients have twenty exceptions. Their common structure allows the excess to be bounded separately after summation. The next two certificates have no exceptions and apply in any fixed ordering of the rows and columns.

## 20   Nine classes of ordered cell pairs

Begin with any bijection between the two colour sets and put matched colours at the same index. A cell can now be read as a directed edge i→j, loops allowed. The table below is invariant under simultaneous renaming, reversal of both edges and interchange of the two cells.

       k   Description   Size   Cₖ

       0   Same diagonal cell   5   −12

       1   Same off-diagonal cell   20   18

       2   Distinct diagonal cells   20   0

       3   Loop incident to a nonloop   80   9

       4   Loop disjoint from a nonloop   120   5

       5   Distinct nonloops with common source or target   120   −6

       6   Opposite nonloops   20   −30

       7   Remaining chains on three labels   120   −10

       8   Four different labels   120   10

For example, class 3 has twenty nonloops, two choices for the incident endpoint and two choices for which edge comes first, giving eighty. Class 7 excludes opposites, which use only two labels. The sizes sum to 625.

## 21   The local test and its twenty exceptions

Choosing five cells with repetition specifies an integer multiplicity table of mass five. Sorting the cell numbers gives a unique representation. Stars and bars yields the binomial coefficient C(29,5)=118755.

For each table count the five positions once by old colour and once by new colour to obtain g. Next visit the twenty ordered pairs of distinct positions among the five and add the coefficients in Section 20. Different positions can occupy one cell. In that event class 0 or 1 applies.

    W_C(u) ≤ 24g(u)+360·[some off-diagonal cell has multiplicity five] .

Without correction there are 3370 equalities. The twenty strict violations put all five positions in a single off-diagonal cell. Then g=0 and W equals 20·18=360. With the correction there are 3390 equalities.

## 22   Accounting for exceptional mass

Let zᵢⱼ count far vertices with all five positions in Uᵢⱼ. A vertex cannot contribute to two such counts. Apply Section 08, sum the comparison from Section 21 and divide by twenty to obtain

    24L ≥ W_C(v)−18Σᵢ≠ⱼ zᵢⱼ ≥ W_C(v)−18Σᵢ≠ⱼ c(vᵢⱼ) .

The sign of the correction matters. Replacing z by an upper bound can only lower the right side. If a cell of width two were allowed capacity two instead of zero, a matrix with twenty such off-diagonal cells would lose an extra 720 in the numerator, weakening the resulting loss bound by thirty.

A different bijection changes which cells are charged. The left-hand side is the same L for every choice, so one can maximize the right side over all bijections. A trial match carries no assumption that the corresponding rim classes already coincide.

## 23   Expansion of the nine moments

Write T for the diagonal sum, H for its sum of squares, F₂ for the sum of squares in the full table and Z for the sum of products of transposed off-diagonal entries. This notation is local to the assignment calculation. Loops have total mass T and nonloops have mass 55−T.

    Z=Σᵢ≠ⱼ vᵢⱼvⱼᵢ .

For each class sum vₐ(vᵦ−[a=b]) to obtain Rₖ. The first three classes separate the diagonal and off-diagonal terms directly. For class 3 the mass of nonloops incident with a loop vᵢᵢ is 2(11−vᵢᵢ), with a further factor two for ordering.

    R₀=H−T ,    R₁=F₂−H−55+T ,    R₂=T²−H .

    R₃=4(11T−H) ,    R₄=2T(55−T)−R₃ .

For class 5 square each off-diagonal row sum, subtract the squares of the individual nonloops, and add the identical column contribution. Here Σ(11−vᵢᵢ)²=605−22T+H.

    R₅=2(605−22T+2H−F₂) ,    R₆=Z .

## 24   Cancellation of the transpose moment

For class 7 fix the common label and choose an incoming and an outgoing edge. Each direction has mass 11−vᵢᵢ. When the two free endpoints coincide, the pair was already assigned to class 6 and must be removed. The reverse order makes a second contribution. The remaining nonloop pairs form class 8.

    R₇=2(605−22T+H−Z) .

    R₈=(55−T)²−(F₂−H)−R₅−R₆−R₇ .

The total coefficient of Z in the weighted sum is −30+20+10=0. The T² terms cancel between R₄ and R₈. What remains is linear in T, H and F₂.

    W_C(v)=1240T−140H+40F₂−14300 .

This turns a problem sensitive to pairs of matched positions into a sum of five individual contributions. Changing the coefficient of class 6 alone would generally bring Z back and invalidate the recurrence below.

## 25   An assignment of order five

Initially treat all cells as off-diagonal. For a width x chosen on the diagonal, restore its capacity correction and include its effect on T and H. Define

    b(x)=40x²−18c(x) ,      d(x)=1240x−140x²+18c(x) .

    N(v)=Σᵢⱼ b(vᵢⱼ)−14300+max_π Σᵢ d(vᵢ,π(i)) .

The maximum is over permutations of the five labels. Every actual width table satisfies 24L≥N(v). The following six entries suffice for all arrays in the search.

       x   0   1   2   3   4   5

       c   0   0   0   3   12   20

       b   0   40   160   306   424   640

       d   0   1100   1920   2514   2936   3060

The first program indexes states by the subset of occupied columns. The empty state has value zero. Try each remaining column j for the next row, add d and retain the maximum on the resulting subset. Given the last column choice the preceding part must be optimal on its own subset, proving the recurrence. The second program tries all 120 permutations.

## 26   A strict improvement on the even table

Take v with a three at each diagonal position and a two at every off-diagonal position. Each row and column has profile 22223. Since d(3)>d(2), matching on all five threes is optimal.

    T=15 ,     H=45 ,     F₂=125 ,     Σᵢ≠ⱼ c(vᵢⱼ)=0 .

    N=1240·15−140·45+40·125−14300=3000 .

Consequently L≥125, forty-one above the row bound of 84. The array is uniform in two useful senses. All local profiles are identical, and the larger cells never compete for a row or column. The latter property allows the matching gain to be collected five times.

In particular, even if a minimum for full splitting is attained, joining independent single-row optima does not justify it. Searching for smaller values requires allowing the larger cells of several rows to compete for one column.

## 27   Converting a contradiction hypothesis into budgets

Suppose h=5 and L≤101. Interchange the colourings if needed to obtain R₀≤S₀. This merely transposes the width table. Section 09 gives the following constraints.

    R₀+S₀ ≤ 12120 ,     R₀ ≤ 6060 ,     K(vᵢ) ≤ 2060 .

The last inequality follows because each of the four other rows requires at least 1000. The same 2060 restriction cannot be imposed indiscriminately on columns. We require only the original conditions on the actual sums of the two sets of prices.

Both programs use prices scaled by seven to obtain integers. The row side has budget 42420 and the total budget is 84840. Only the following twelve individual profiles remain available on the cheaper side. No entry can exceed five.

       v   7K   v   7K   v   7K

       01244   13720   02333   14000   11333   12600

       01334   14280   11144   12960   12224   7560

       02225   12600   11225   11200   12233   7000

       02234   12600   11234   11200   22223   7000

## 28   Completing an array by rows

Order the five rows by the lexicographic order of their profiles. For each of the first four rows choose a profile starting at the previous profile index, allowing repetition. Discard a branch if its running price plus 7000 per remaining row exceeds 42420. For each admissible profile try its distinct coordinate permutations.

Once a column exceeds eleven, no future nonnegative entry can repair it. After four rows, each fifth-row entry is eleven minus its current column sum. The row total is automatically eleven, since the target total is 55 and the preceding rows use 44. Its profile order, split condition and the full row budget must still be checked.

Now sort each column separately for the price lookup. These sorted columns are used only for lookup. The optimization of N must take place on the original matrix, preserving the actual alignment.

## 29   Symmetry reductions that preserve coverage

Choose a lexicographically least row-major representation among those with sorted profiles. Two equal-profile rows in decreasing order could be interchanged to obtain a smaller representative. If two adjacent columns with identical prefixes were to have a decreasing pair of next entries, interchanging the entire columns would decrease the first differing entry. Both exchanges preserve row profiles.

The first enumeration applies these two necessary conditions through the first four rows. It makes no equal-profile ordering demand on the forced last row. At least the minimum representative of each class survives. Multiple representations may remain, so these counts should not be interpreted as counts of geometric objects.

A second row enumeration sorts only the first row, allows arbitrary order among rows of equal profile thereafter and removes the prefix restriction. Profiles themselves remain nondecreasing. One may sort the profiles first and then permute columns once, so this wider search also has full coverage.

## 30   Independent reconstruction by columns

The other program starts with multisets of five row profiles. The twelve available profiles yield 124 multisets within the scaled budget of 42420. Store the unused digits of each row with multiplicities.

Build a column by taking one remaining digit per row with sum eleven. The new column must be lexicographically at least the preceding one. While prefixes agree, the next digit cannot be smaller. After a strict increase, later digits are free of that ordering restriction. Decrement the selected multiplicity on entry and restore it on return.

Every matrix admits a sorting of its whole columns. The digits consumed in this order are available in the respective row bags, so the correct branch never encounters a negative multiplicity. Add each completed column's price, reserving 7000 per column still missing. This search does not use the forced fifth-row formula.

## 31   Reconciling three enumerations

The stage of the first numerical column depends on the algorithm. The two row methods count after completing the fifth row but before the column-price test. The column method counts after enforcing the total bound and before comparing the two directions. The last two columns use identical conditions.

       Method   Intermediate   Budget passes   N≤2424

       Ordered prefixes   3461   2023   7

       First row fixed   34190   20074   11

       Column multisets   5762   5405   10

Group each budget-feasible table by its five row profiles. All three procedures yield the same 79 groups, with identical minimum and maximum N in every group. Appendix B records the group values, including the differing representation counts.

As a smaller regression test at L≤100, the column method leaves 4991 representations and the ordered-prefix method 1794. The two representation counts have no reason to coincide.

## 32   Counting matrix orbits

For a matrix try all 120 column permutations. For each permutation sort the five rows lexicographically and read off the resulting string. Repeat after transposition and take the least of the 240 strings. Tables equivalent by row and column permutations or transposition have the same least string. Conversely a common least string exhibits transformations of each matrix into the same array.

The 5405 column-generated representations give 628 equivalence classes. N is constant on each class. Row and column permutations only rename the matchings, and transposition pairs each matching with its inverse. The column program checks agreement of N when it encounters a repeated least string.

The budgets can be tight on both sides. Ties between the two directional prices allow both orientations, so changing the profile group under transposition cannot remove the last admissible representative.

## 33   The five residual arrays

The contradiction assumption requires N≤24·101=2424. Only groups 5, 18, 23, 56 and 77 in Appendix B can pass. Each column below lists the five rows of one matrix, reordered if necessary for use with a single orbit table.

       Row   A   B   C   D   E

       0   01334   02234   02333   11333   12233

       1   23222   23321   23222   14222   13322

       2   33221   32222   32222   32222   32222

       3   32222   32222   32222   32222   32222

       4   32222   32222   32222   32222   32222

       7R₀   42280   40600   42000   41160   35000

       7S₀   42560   42560   42000   41160   40600

       N   2390   2364   1944   2284   1864

For A the scaled prices sum to 84840, exactly exhausting the total budget. A strict inequality in either program would miss A. The assignment bound is weakest on E. Its last three rows all compete for the same first column.

## 34   Direct checks of the assignment values

List the chosen column numbers in order from row zero to row four. The table gives one maximizing permutation, its sequence of diagonal widths, the full sum of squares and the off-diagonal capacity sum.

       Array   π   Diagonal   F₂   Σc

       A   41023   43322   137   15

       B   41023   43322   135   12

       C   21034   33322   131   12

       D   21034   34322   133   12

       E   31024   33322   129   12

For A one has T=14 and H=42. Section 24 gives 1240·14−140·42+40·137−14300=2660. Deducting 18·15 gives 2390. Relative to A, array B loses two units of the squared norm while paying for three fewer units of capacity. Its numerator is therefore smaller by 80−54=26.

The displayed permutations prove attainability of these values. Maximality comes from the subset recurrence and the independent permutation check. For excluding an array already above the threshold, just one sufficiently good permutation would suffice.

## 35   Distinguishing two rows and one column

The five arrays in Section 33 have a common feature. The first two entries in column zero are either zero and two, or one and one. In the first case the mixed moment between the two cells is zero. In the second, the internal factorial moment in each cell vanishes. This suggests two different coefficient choices.

Preserve the first two rows as a set and the last three as a set, permitting arbitrary rearrangements within each set. Fix column zero and permute the other four columns. Also exchange the order of the two cells. The coefficients will be invariant under these transformations. The array itself need not be invariant.

There are 2·6·24=288 row and column operations, supplemented by pair reversal. They give 21 orbits. Represent each orbit by the lexicographically least ordered cell pair (a,b) and number the representatives in increasing order from zero through twenty.

## 36   Recognizing orbits without generating a group

For a pair (i,j),(k,l) record five integers. First record how many positions lie in the first two rows, and whether the two rows agree. Next count the positions in column zero and record whether the columns agree. Finally count how many positions are both in the first two rows and in column zero.

These data are invariant under the allowed transformations. Conversely, they recover which rectangular part contains each position up to interchange. Indeed, the four block counts are determined by the two margins, their intersection and the total two. If two positions use the same row group or column group, the equality indicators specify how many distinct labels are needed.

Map the labels that occur and extend arbitrarily to permutations of the unused labels within each group. This proves that pairs with the same five entries lie in one orbit. The first program generates orbits by disjoint sets, while the second looks up the five integers directly.

## 37   Two integer vectors

Number the orbits as in Section 35. In each group of seven orbits, rows U and V give the coefficients of two quadratic forms. Each entry multiplies the sum over all ordered pairs in its orbit. No division by orbit size is made.

       k   0   1   2   3   4   5   6

       U   0   −167   −20000   716   −107   −575   0

       V   −20000   −167   −1000   592   111   −538   0

       k   7   8   9   10   11   12   13

       U   111   −1000   −889   541   666   89   0

       V   111   −1000   −889   592   666   100   0

       k   14   15   16   17   18   19   20

       U   250   213   −400   0   −167   −1000   246

       V   250   111   −470   0   −167   −1000   239

Orbit 2 is the pair between the first two entries of column zero, in either order. One width there vanishes in A, B and C. Orbit 0 counts internal ordered pairs in the same two cells, both of width one in D and E. Thus the large negative coefficient of each vector costs nothing on its intended targets.

## 38   Testing the whole local table

For every multiplicity table of mass five, compute both ordered sums. The first program chooses five nondecreasing cell numbers. The second visits cell numbers from zero to twenty-four, deciding how much of the remaining mass to place at each cell. Once no mass remains, all subsequent cells are zero. Both traversals test

    W_U(u) ≤ 1000g(u) ,    W_V(u) ≤ 1000g(u) .

There are 118755 tests per inequality. The first form U has exactly 25 tight inputs and V has 23. Both minimum slacks are zero. The checks include inputs a particular width table might disallow. For instance all five positions are tried in a cell even if its eventual width is only two.

Both inequalities therefore transfer by Section 19 without any additional capacity correction. The two implementations classify pairs from scratch and independently visit all inputs.

## 39   The last five dot products

Appendix C gives the sum of vₐ(vᵦ−[a=b]) in each orbit. Compute the twenty-one entries in the row order of Section 33 and dot them with the two vectors. The last column uses only the bounds in this section.

       Array   W_U   W_V   L ≥

       A   101326   65910   102

       B   103522   68062   104

       C   103522   68062   104

       D   57990   101026   102

       E   57990   101026   102

For example the orbit moments of B minus those of C differ only in entries 6 to 9, by 4, −4, −4 and 4. Both coefficient vectors there read 0, 111, −1000 and −889, so the difference of dot products vanishes. The same cancellation occurs for D and E.

The smallest exclusion margin is 26, namely 101026−101000. Rounding the ratio to the nearest integer first would lose this margin. Each of the five cases contradicts L≤101, so full splitting forces L≥102.

## 40   A width table that passes the next threshold

To examine the limit of these tests take rows 12233, 22322, 23222, 32222, 32222 in order. The matrix is symmetric. Each direction has one profile 12233 and four copies of 22223. Hence R₀=S₀=5000.

Testing all 120 matchings yields N=2432. For U and V try the ten choices of two distinguished rows and the five choices of distinguished column. The maxima are −22608 and 20344, respectively. Other orderings are covered by the orbit symmetry. Transposition gives no further table.

    24·101=2424 < 2432 ≤ 2448=24·102 .

The inequalities of Sections 09, 25 and 38 therefore leave this table when L=102 is allowed. The example witnesses a limitation of these necessary tests. We have not constructed a multiplicity distribution at the 2970 far vertices for this table or arranged graph adjacencies.

## 41   Returning to the three shared colours at width one

It remains to strengthen h=2,d=1. Write δ for the sum of the three shared colour deficits. Put F₀=f(a)+f(b)+f(c), so ΣF₀=20δ. Let r=x+y and retain s=p+q. Set e=0 if either x or y is five, or if one is four and s=1. At every other vertex put e=φ(x)+φ(y).

    J₀=3g−4r+8s+φ(x)+φ(y)+8xy−10rs−4F₀ .

    J₀ ≥ 3e ≥ 0 .

The second verifier checks this inequality on the same 301 ordered vectors. It retains the repeated positions of a large cell that are not accounted for by monochromatic vertices. Dropping e suffices to bound total loss. We retain it for the endpoint description of the symmetric difference.

## 42   An upper bound on the deficit of the common colours

Sum on the far region. The width and mixed moment formulas give Σr=5400, Σs=540, Σ(φ(x)+φ(y))=3600, Σxy=2000 and Σrs=800. Consequently

    ΣJ₀=60L−21600+4320+3600+16000−8000−80δ

    =20(3L−284−4δ) ≥ 3Σe .

For L≤98 nonnegativity requires δ≤2. At L=99 one has δ≤3. Since δ is the sum of three nonnegative integers, at least one colour reaches 110 in the former case. In the latter case either a colour reaches 110 or all three monochromatic blocks have size 109.

Section 18 treated simultaneous saturation of all three colours. Here a single saturated colour must force L≥100. We construct a binary variable from that colour with prescribed mixed moments against the other two.

## 43   A single saturated colour suffices

Suppose the block for b reaches 110. The loss identity restricts b to zero, one or five. Put z=[b=1] and w=a+c−z. The quantity w may be negative. Correct the slack H of Section 15 as follows.

    Q=H−20s(w−z)+14w(5−w)−(32w+24)z+12(a−z)(c−z) .

There are 232 admissible ordered local vectors. The table gives the minimum of Q for fixed z and a+c. For b=5 every other entry is zero and Q vanishes, sharing a table position with some cases at b=0.

       z / a+c   0   1   2   3   4   5

       0   0   0   0   0   60   0

       1   0   0   0   0   0   —

Thus Q is pointwise nonnegative. To see why the last term matters take a=c=1, b=0, p=q=1 and x+y=1. Then H=−16 and w=2. The first four terms sum to −12, exactly compensated by the final term.

## 44   Why the corrections sum to zero

The difference between z and b is supported on b=5, where all other multiplicities vanish. Products of z with a,c,s thus equal the corresponding products with b. Also Σz=Σz²=2420.

    Σaz=Σcz=Σac=2420 ,    Σas=Σcs=Σzs=440 .

    Σw=3520 ,    Σw²=7920 ,    Σwz=2420 .

Expand the square using Σa²=Σc²=5170 and the first line. It follows that Σs(w−z)=0 and Σ(a−z)(c−z)=0. The other two corrections sum separately to 14·9680 and −56·2420, which cancel.

    0 ≤ ΣQ=ΣH=60(L−100) .

Combining this with Section 42 rules out L≤98. It would force a saturated common colour and hence L≥100. At L=99 each common colour must have deficit one. No overall saturation of either colouring is assumed.

## 44A   A congruence within one colouring

We can also exclude L=99. The needed lemma is Study578.gapPair from study 578. We give the derivation to check its domain. Fix two distinct colours i,j on one side. Write w=Wᵢ−Wⱼ and p₀=Pᵢ−Pⱼ. Let d₀ be the difference of their counts restricted to mixed far vertices on this side, extended by zero.

    Aw=2w+5p₀+d₀ ,      Σw=0 ,      |d₀|≤4 .

    (A+3I)d₀=5(10w−3p₀−Ap₀) .

Apply A again and eliminate A². By Section 06 the square sum of colour i after deleting pure points is 2970+2200−25|Pᵢ|=2420+25δᵢ. The cross product stays at 2420, giving

    Σd₀² = 25(δᵢ+δⱼ) ,     Ad₀ ≡ 2d₀  (mod 5) .

Let D₀ indicate the support of d₀. If d₀(x) is nonzero, every neighbour y of x satisfies (AD₀)(y)+D₀(y)≥2. Otherwise y lies outside the support and its sole support neighbour is x. The congruence would make d₀(x) divisible by five, a contradiction.

Summing over these 57 neighbours gives 114≤56+ΣD₀ and thus Σd₀²≥58. Empty support gives square sum zero. Hence

    δᵢ+δⱼ = 0    or    δᵢ+δⱼ ≥ 3 .

## 44B   Why the total cannot stop at 1001

Section 44 forces all three common blocks to have size 109 at L=99. Taking two of them in one colouring gives deficit sum two, contrary to Section 44A. Thus L≥100 for two split rows. This argument compares colours on one side, with no congruence between different colourings.

At L=100 or 101, Section 42 gives 4δ≤19, hence δ≤4. If all three deficits were positive, summing the three pair bounds would give 2δ≥9. With exactly one zero, the other two would each be at least three. Thus at least two classes are saturated and the last deficit is zero, three or four.

    (δₐ,δᵦ,δ(c)) ∈ {(0,0,0), (0,0,3), (0,0,4)}

The display allows permutations of the common colours. Corresponding pure blocks on the two sides coincide since the pentagon and the rim classes determine them.

## 45   Symmetric difference at the endpoint

Assume h=2, d=1 and L=100. Let n count vertices with x=5 or y=5, and k count those having four positions in a large cell and s=1. Put S=Σe. The first type is monochromatic on both sides, the second on exactly one. Conversely a vertex monochromatic on just one side must place five positions in an active colour. The small cell can hold at most one position, so this vertex contributes to k.

    20n+12k+S=3600 ,     2(330−δ+n)+k=1100−L .

The first equation adds the factorial moments of the two large cells. The second counts vertices pure on both sides twice and those pure on just one side once. Eliminating n gives 10(L−80)=20δ+2k+S. At L=100 this is 2k+S=200−20δ.

Choose a saturated common colour b. The nonnegative Q of Section 43 has zero sum, so it vanishes pointwise. Let τ=Σbpq count how many of the twenty vertices with p=q=1 also meet this colour. In the 232 rows with b=0,1,5 check the rows satisfying Q=0. Write κ for the indicator of a change of purity. Then

    κ + 2pq = s−bs+2bpq ,       0≤bpq≤pq .

Substitute directly for s=0 or 2. At s=1 and b=1 there is no space for a large cell of multiplicity four. At s=1 and b=0, equality Q=0 forces x or y to be four. For b=5 we have s=0. Sum using Σs=540, Σbs=440 and Σpq=20.

    k=60+2τ ,      S=80−20δ−4τ ,      0≤τ≤20−5δ .

    |B∩B′|=470−τ ,      |B∪B′|=530+τ .

Here B and B′ are the respective sets of pure far vertices. Since k determines τ, the count is independent of the saturated common colour chosen.

       δ   τ   k   S

       0   0–20   60–100   0–80

       3   0–5   60–70   0–20

       4   0   60   0

In this table k moves in steps of two and S in steps of four. Entries within a row are linked. The ranges are necessary conditions only. Appendix D1 excludes τ=19 and D4 excludes δ=3 for graphs.

## 46   Which large cell carries the remaining pairs

Split k, n and S according to the large cell involved. For the cell counted by x write kₓ,nₓ,Sₓ. Its width is ten and it supplies 1800 internal ordered pairs.

    20nₓ+12kₓ+Sₓ=1800 .

Both components of S are divisible by four. If S=4, only one cell carries the residual. A positive factorial contribution is at least two and a triple already contributes six. Exactly two different far vertices therefore give a double in that cell. The other cell has no such remaining repetitions.

If Sₓ=0, division by four and reduction modulo five imply that kₓ is divisible by five. At Sₓ=4 we have 3kₓ+1 divisible by five, hence kₓ has residue three. In the branch δ=4 both components of k are multiples of five and sum to 60. This only concerns repetitions in the large cells.

## 47   A unit deficit in an arbitrary class

We now leave the endpoint and work with one colour class U of width eleven and pure block size 109 in any one colouring. Write u for AU restricted to F, extended by zero. Section 04 gives AU=11C+2U+u. Apply A and evaluate at y∈U using the graph identity.

    (Au)(y)=56+55−2−11−4=94 .

At the 54 far neighbours of y subtract one occurrence for y itself. Forty opportunities to appear with another member of U remain. A monochromatic neighbour uses four. Write mᵧ for their number. Then eᵧ=10−mᵧ is nonnegative and

    Σᵧ∈U eᵧ=55·10−5·109=5 .

Join two vertices of U when they occur together at a nonmonochromatic far vertex, testing monochromaticity in one fixed colouring. A pair cannot occur twice, by exclusion of quadrangles. The resulting simple graph has degrees 4eᵧ. There are at most five positive-degree vertices, and any positive degree requires at least five. Thus exactly five vertices have positive degree. They are pairwise joined, each with eᵧ equal to one.

For an operator proof extend e by zero off U. Put T=max(0,u−F−4P), using indicators of the far region and the pure block. For y∈U every far neighbour of y contains at least one U position, so (AT)(y)=94−54−4mᵧ=4eᵧ.

For t adjacent to y we have (Ae)(t)≥eᵧ+T(t). When T(t)>0 there are T(t) other neighbours in U, each with (AT)>0 and hence integral deficit at least one. Sum over the 57 neighbours of y and apply the quadratic graph identity.

    61eᵧ ≤ (A²e)(y) = 56eᵧ+5−(Ae)(y) .

Thus eᵧ≤1. At eᵧ=1 we have (Ae)(y)=0 and (Ae)(t)=1+T(t) for every neighbour t. This gives a local equality for testing the five vertices.

## 48   Grouping the ten exceptional pairs

In the auxiliary graph of Section 47 two vertices in one rim group cannot be adjacent, since a far vertex uses just one point per group. The five vertices therefore have distinct groups. Each nonmonochromatic vertex with at least two members of U contributes a clique on these five points. Different vertices give edge-disjoint cliques.

A clique of order four uses six edges. The remaining four all touch the fifth point and must occur singly. In the absence of a four-clique, two triangles share at most one vertex. Only two vertices lie outside the first triangle. Every further triangle needs the edge joining those two, so at most one further triangle occurs.

       Doubles   Triples   Quadruples   Vertices with repetition

       10   0   0   10

       7   1   0   8

       4   2   0   6

       4   0   1   5

A unit deficit need not force ten doubles by this count alone. The classification concerns an arbitrary single colouring. Section 44B has already ruled out assigning a unit deficit to any common colour of an exchange at total 999 or 1000.

## 49   Which common-class patterns survive at the endpoint

We now combine the slack in Section 41 with the set difference in Section 45. A quadruple in a common colour costs at least twenty units of J₀ and a triple at least eight. Remaining pairs in the large cells must also be paid for.

Let Iⱼ indicate that one of a,b,c equals j and put Nⱼ=ΣIⱼ. Triples and quadruples are mutually exclusive. Evaluate the following inequality on the 301 rows of Section 41 and sum at L=100.

    J₀ ≥ 20I₄ + 8I₃ + 3e .

    20N₄ + 8N₃ + 3S ≤ 320−80δ .

For δ=4 the right side vanishes. There are no triples or quadruples and S=0. The last common class has repetition cost 20·4=80. Each double contributes two, so exactly forty far vertices carry a double of this colour. Section 45 gives intersection size 470 and union size 530.

For δ=3 substitute S=20−4τ to obtain 20N₄+8N₃≤20+12τ. At τ=0 at most one quadruple is possible and its presence excludes all triples. For δ=0 the three common classes are saturated, so Section 18 synchronizes their counts at mixed far vertices.

## 50   Combining the branches

Inequivalent colourings have h between two and five. We collect the bounds verified directly in this paper. Some individual exchange widths admit stronger prior estimates.

       Branch   L ≥   M+M′ ≤   Sections

       h=2, d=1   100   1000   41–44B

       h=2, d≥2   136   964   13

       h=3   120   980   09–12

       h=4   120   980   09–12

       h=5   102   998   19–39

A total of at least 1001 forces h=0 and hence a unique relabelling. Equivalent assignments have equal counts, so the odd total 1001 itself cannot occur. Counts of at least 501 and 500 on the two sides force both to be equal and at least 501. Inequivalent assignments of total 999 or 1000 must exchange two five-vertex components and retain at least two complete saturated classes.

Equivalence gives equal counts and matching blocks. No inference from M≥501 to M=550 is made. The theorem allows the logical possibility of two coincident but unsaturated assignments.

## 51   Scope and reproduction

The supplement records 36 row certificates, 79 profile combinations and orbit moments for the five residual classes. The package includes rows609.js and columns609.js. The first recomputes prices by rational optimization and the second substitutes scaled integer certificates.

The second program also checks the seven-cell inequalities, orbit forms, column enumeration and the symmetric benchmark of Section 40. All finite inequalities use integer comparisons. The rational basis updates use arbitrary-precision integers with separate checks of primal feasibility, dual feasibility and objective equality.

Run sh replay.sh with Lean 4.19.0 and python check.py with Python 3.11 and Node.js 18 or later. Lean derives the two-row bound of 1000, the endpoint set counts, the five vertices for a unit deficit and the joint bound in Section 49 from graph and colouring data. Entry points are P609.fromGraph, P609.endpoint and Defect609.support. Refine.exclude98 proves the exclusion in Appendix D. A separate integer check covers 27 census certificates. Exclusion of three to five split rows relies on written proofs and separate enumeration. The full 1001 theorem has only partial formal coverage. Attainment of 1000, compatibility across pentagons and degree-57 existence remain unsettled.

## Appendix A   Row certificates 01–04

Indices run from 0 to 4. Mij multiplies uᵢ(uⱼ−[i=j]). Omitted coefficients vanish. Evaluate at the widths and multiply by 20 to recover the bound K. The counts n and z cover admissible vectors of mass two through five and those tight, respectively. Δ denotes 42 times the least strictly positive slack. The zero vector and admissible unit vectors are tight and omitted from n.

       ID   v   K   n   z   Δ

       01   0 0 0 1 10   2400   8   7   1008

       02   0 0 0 2 9   3800   15   8   1008

       03   0 0 0 3 8   4680   18   13   504

       04   0 0 0 4 7   4480   18   10   168

### 01    ·    v = (0 0 0 1 10)

M34=12

### 02    ·    v = (0 0 0 2 9)

M33=-13    M34=12

### 03    ·    v = (0 0 0 3 8)

M33=-9    M34=12

### 04    ·    v = (0 0 0 4 7)

M34=8

## Appendix A   Row certificates 05–08

       ID   v   K   n   z   Δ

       05   0 0 0 5 6   4800   18   10   168

       06   0 0 1 1 9   3600   16   11   1008

       07   0 0 1 2 8   3800   28   12   1008

       08   0 0 1 3 7   4080   32   15   126

### 05    ·    v = (0 0 0 5 6)

M34=8

### 06    ·    v = (0 0 1 1 9)

M23=-36    M24=12    M34=12

### 07    ·    v = (0 0 1 2 8)

M23=-36    M24=12    M33=-13    M34=12

### 08    ·    v = (0 0 1 3 7)

M23=9    M24=-3    M33=-9    M34=12

## Appendix A   Row certificates 09–12

       ID   v   K   n   z   Δ

       09   0 0 1 4 6   3840   32   12   168

       10   0 0 1 5 5   3600   32   12   168

       11   0 0 2 2 7   3440   44   11   168

       12   0 0 2 3 6   3440   48   16   126

### 09    ·    v = (0 0 1 4 6)

M23=-12    M24=8    M34=8

### 10    ·    v = (0 0 1 5 5)

M23=8    M24=-12    M34=8

### 11    ·    v = (0 0 2 2 7)

M22=-1    M23=-12    M24=8    M33=-1    M34=8

### 12    ·    v = (0 0 2 3 6)

M22=-4    M23=9    M24=-3    M33=-9    M34=12

## Appendix A   Row certificates 13–16

       ID   v   K   n   z   Δ

       13   0 0 2 4 5   2840   48   15   168

       14   0 0 3 3 5   3000   52   15   210

       15   0 0 3 4 4   2760   52   26   252

       16   0 1 1 1 8   3600   31   16   1008

### 13    ·    v = (0 0 2 4 5)

M22=1    M23=-10    M24=6    M34=8

### 14    ·    v = (0 0 3 3 5)

M22=-9    M23=12    M24=7    M33=-9    M34=7    M44=-3

### 15    ·    v = (0 0 3 4 4)

M22=-9    M23=12    M24=12    M34=-6

### 16    ·    v = (0 1 1 1 8)

M12=-36    M13=-36    M14=12    M23=-36    M24=12    M34=12

## Appendix A   Row certificates 17–20

       ID   v   K   n   z   Δ

       17   0 1 1 2 7   3240   51   12   168

       18   0 1 1 3 6   3240   56   18   126

       19   0 1 1 4 5   2640   56   16   168

       20   0 1 2 2 6   2800   76   16   168

### 17    ·    v = (0 1 1 2 7)

M12=-12    M13=-12    M14=8    M23=-12    M24=8    M33=-1    M34=8

### 18    ·    v = (0 1 1 3 6)

M12=-18    M13=9    M14=-3    M23=9    M24=-3    M33=-9    M34=12

### 19    ·    v = (0 1 1 4 5)

M12=8    M13=8    M14=-12    M23=-12    M24=8    M34=8

### 20    ·    v = (0 1 2 2 6)

M12=-12    M13=-12    M14=8    M22=-1    M23=-12    M24=8    M33=-1    M34=8

## Appendix A   Row certificates 21–24

       ID   v   K   n   z   Δ

       21   0 1 2 3 5   2360   81   19   126

       22   0 1 2 4 4   1960   81   16   224

       23   0 1 3 3 4   2040   86   18   210

       24   0 2 2 2 5   1800   106   20   252

### 21    ·    v = (0 1 2 3 5)

M12=-18    M13=9    M14=-3    M22=-4    M23=9    M24=-3    M33=-9    M34=12

### 22    ·    v = (0 1 2 4 4)

M12=8/3    M13=14/3    M14=-6    M22=1    M23=-6    M24=14/3    M34=20/3

### 23    ·    v = (0 1 3 3 4)

M12=7    M13=7    M14=-18    M22=-9    M23=12    M24=7    M33=-9    M34=7    M44=-3

### 24    ·    v = (0 2 2 2 5)

M11=1    M12=-8    M13=-8    M14=6    M22=1    M23=-8    M24=6    M33=1    M34=6

## Appendix A   Row certificates 25–28

       ID   v   K   n   z   Δ

       25   0 2 2 3 4   1800   111   23   21

       26   0 2 3 3 3   2000   116   38   420

       27   1 1 1 1 7   3040   58   14   168

       28   1 1 1 2 6   2600   90   19   168

### 25    ·    v = (0 2 2 3 4)

M11=1/2    M12=-9    M13=23/2    M14=-13/2    M22=1/2    M23=23/2    M24=-13/2    M33=-9    M34=12

### 26    ·    v = (0 2 3 3 3)

M11=-4    M12=-3    M13=-3    M14=-3    M22=-9    M23=12    M24=12    M33=-9    M34=12    M44=-9

### 27    ·    v = (1 1 1 1 7)

M01=-12    M02=-12    M03=-12    M04=8    M12=-12    M13=-12    M14=8    M23=-12    M24=8    M34=8

### 28    ·    v = (1 1 1 2 6)

M01=-12    M02=-12    M03=-12    M04=8    M12=-12    M13=-12    M14=8    M23=-12    M24=8    M33=-1    M34=8

## Appendix A   Row certificates 29–32

       ID   v   K   n   z   Δ

       29   1 1 1 3 5   2160   96   22   126

       30   1 1 1 4 4   12960/7   96   18   288

       31   1 1 2 2 5   1600   128   28   168

       32   1 1 2 3 4   1600   134   25   21

### 29    ·    v = (1 1 1 3 5)

M01=-18    M02=-18    M03=9    M04=-3    M12=-18    M13=9    M14=-3    M23=9    M24=-3    M33=-9    M34=12

### 30    ·    v = (1 1 1 4 4)

M01=-24/7    M02=-24/7    M03=6/7    M04=6/7    M12=-24/7    M13=6/7    M14=6/7    M23=6/7    M24=6/7    M34=36/7

### 31    ·    v = (1 1 2 2 5)

M01=8    M02=-12    M03=-12    M04=8    M12=8    M13=8    M14=-12    M22=-1    M23=-12    M24=8    M33=-1    M34=8

### 32    ·    v = (1 1 2 3 4)

M01=-9    M02=-9    M03=23/2    M04=-13/2    M12=-9    M13=23/2    M14=-13/2    M22=1/2    M23=23/2    M24=-13/2    M33=-9    M34=12

## Appendix A   Row certificates 33–36

       ID   v   K   n   z   Δ

       33   1 1 3 3 3   1800   140   41   630

       34   1 2 2 2 4   1080   172   34   252

       35   1 2 2 3 3   1000   178   29   210

       36   2 2 2 2 3   1000   222   86   840

### 33    ·    v = (1 1 3 3 3)

M01=-18    M02=-3    M03=-3    M04=-3    M12=-3    M13=-3    M14=-3    M22=-9    M23=12    M24=12    M33=-9    M34=12    M44=-9

### 34    ·    v = (1 2 2 2 4)

M01=-8    M02=-8    M03=4    M04=6    M11=1    M12=-8    M13=4    M14=6    M22=1    M23=4    M24=6    M33=1    M34=-6

### 35    ·    v = (1 2 2 3 3)

M01=-18    M02=-18    M03=7    M04=7    M11=-4    M12=-18    M13=7    M14=7    M22=-4    M23=7    M24=7    M33=-9    M34=12    M44=-9

### 36    ·    v = (2 2 2 2 3)

M00=1    M01=-8    M02=-8    M03=-8    M04=12    M11=1    M12=-8    M13=-8    M14=12    M22=1    M23=-8    M24=12    M33=1    M34=12    M44=-9

## Appendix B   Profile combinations 01–16

Each digit string is one sorted width row. The five profiles are in lexicographic order. A orders equal column prefixes and equal row profiles during the first four steps. B sorts only the first row within its column orbit. C builds a multiset of columns. Counts are surviving representations after the price tests. The last two columns give the minimum and maximum optimized numerators in that group. All three procedures give identical endpoints.

       ID   Profiles   A   B   C   Min   Max

       1   01244-12233-12233-12233-22223   3   30   15   3008   3008

       2   01244-12233-12233-22223-22223   5   16   8   2982   2982

       3   01334-12233-12233-12233-22223   9   84   42   3036   3630

       4   01334-12233-12233-22223-22223   5   20   10   3010   3010

       5   01334-12233-22223-22223-22223   2   3   3   2390   2390

       6   02234-12224-12224-12224-12233   11   66   33   4812   4812

       7   02234-12224-12224-12224-22223   3   18   9   4192   4192

       8   02234-12224-12224-12233-12233   22   84   42   3402   4418

       9   02234-12224-12224-12233-22223   16   62   32   3376   4392

       10   02234-12224-12224-22223-22223   2   8   4   3772   3772

       11   02234-12224-12233-12233-12233   61   234   117   3430   4024

       12   02234-12224-12233-12233-22223   21   82   42   3404   3998

       13   02234-12224-12233-22223-22223   19   33   19   2784   3972

       14   02234-12224-22223-22223-22223   2   6   3   3352   3352

       15   02234-12233-12233-12233-12233   32   264   132   3630   3630

       16   02234-12233-12233-12233-22223   14   126   63   3010   3604

## Appendix B   Profile combinations 17–32

       ID   Profiles   A   B   C   Min   Max

       17   02234-12233-12233-22223-22223   12   30   16   2984   3578

       18   02234-12233-22223-22223-22223   3   7   4   2364   2958

       19   02333-12233-12233-12233-12233   19   648   108   3236   3236

       20   02333-12233-12233-12233-22223   10   264   44   2616   3210

       21   02333-12233-12233-22223-22223   7   60   12   2590   3184

       22   02333-12233-22223-22223-22223   2   9   3   2564   2564

       23   02333-22223-22223-22223-22223   2   4   4   1944   1944

       24   11144-12224-12224-12233-12233   2   18   3   3320   4336

       25   11144-12224-12233-12233-12233   1   12   1   3942   3942

       26   11144-12224-12233-12233-22223   1   12   1   3322   3322

       27   11144-12233-12233-12233-12233   16   360   36   3548   3548

       28   11144-12233-12233-12233-22223   3   36   3   2928   2928

       29   11225-12224-12224-12224-12224   14   168   42   5320   5320

       30   11225-12224-12224-12224-22223   2   24   6   4900   4900

       31   11225-12224-12224-12233-12233   39   218   58   4532   4532

       32   11225-12224-12224-12233-22223   11   42   13   3912   4506

## Appendix B   Profile combinations 33–48

       ID   Profiles   A   B   C   Min   Max

       33   11225-12224-12224-22223-22223   1   4   1   4480   4480

       34   11225-12224-12233-12233-12233   59   408   105   4138   4138

       35   11225-12224-12233-12233-22223   13   80   22   3518   4112

       36   11225-12224-12233-22223-22223   3   10   3   3492   4086

       37   11225-12233-12233-12233-12233   79   924   234   3744   3744

       38   11225-12233-12233-12233-22223   17   177   51   3124   3718

       39   11225-12233-12233-22223-22223   7   34   10   3098   3692

       40   11234-12224-12224-12224-12224   23   192   96   4110   5126

       41   11234-12224-12224-12224-12233   17   126   63   3716   4732

       42   11234-12224-12224-12224-22223   8   60   30   4112   4706

       43   11234-12224-12224-12233-12233   176   480   246   3322   4338

       44   11234-12224-12224-12233-22223   31   70   35   3718   4312

       45   11234-12224-12224-22223-22223   6   12   6   3692   3864

       46   11234-12224-12233-12233-12233   206   741   381   3522   3944

       47   11234-12224-12233-12233-22223   37   138   71   3324   3918

       48   11234-12224-12233-22223-22223   5   10   5   3298   3470

## Appendix B   Profile combinations 49–64

       ID   Profiles   A   B   C   Min   Max

       49   11234-12233-12233-12233-12233   218   1560   792   3128   3550

       50   11234-12233-12233-12233-22223   40   246   129   2930   3524

       51   11234-12233-12233-22223-22223   5   14   8   2904   3076

       52   11333-12224-12224-12233-12233   1   12   1   3944   3944

       53   11333-12224-12224-22223-22223   1   6   1   3298   3298

       54   11333-12224-12233-12233-12233   7   132   11   3550   3550

       55   11333-12224-12233-12233-22223   2   36   3   3524   3524

       56   11333-12224-22223-22223-22223   1   2   1   2284   2284

       57   11333-12233-12233-12233-12233   48   1620   138   3156   3156

       58   11333-12233-12233-12233-22223   5   180   15   2536   3130

       59   11333-12233-12233-22223-22223   2   15   3   2510   2510

       60   12224-12224-12224-12224-12224   14   264   44   5100   5100

       61   12224-12224-12224-12224-12233   14   324   60   3690   4706

       62   12224-12224-12224-12224-22223   3   54   9   4680   4680

       63   12224-12224-12224-12233-12233   65   594   108   3296   4312

       64   12224-12224-12224-12233-22223   15   126   27   3692   4286

## Appendix B   Profile combinations 65–79

       ID   Profiles   A   B   C   Min   Max

       65   12224-12224-12224-22223-22223   1   12   2   4260   4260

       66   12224-12224-12233-12233-12233   115   1191   209   2902   3918

       67   12224-12224-12233-12233-22223   28   240   44   3298   3892

       68   12224-12224-12233-22223-22223   11   45   11   3272   3866

       69   12224-12224-22223-22223-22223   1   6   1   3840   3840

       70   12224-12233-12233-12233-12233   97   2340   396   2930   3524

       71   12224-12233-12233-12233-22223   19   495   87   2904   3498

       72   12224-12233-12233-22223-22223   14   102   22   2878   3472

       73   12224-12233-22223-22223-22223   4   27   6   2852   3446

       74   12233-12233-12233-12233-12233   161   3024   756   3130   3130

       75   12233-12233-12233-12233-22223   34   660   171   2510   3104

       76   12233-12233-12233-22223-22223   27   160   43   2484   3078

       77   12233-12233-22223-22223-22223   8   37   13   1864   3052

       78   12233-22223-22223-22223-22223   2   12   6   2432   2432

       79   22223-22223-22223-22223-22223   1   24   1   3000   3000

## Appendix C   Orbits of cell pairs

Cell numbers are a=5i+j. The lexicographically first ordered pair in each orbit is (a,b), with multiplicity m. U and V are integer coefficients. Columns A–E give the orbit moments for the residual cases. Dot products with U and V yield the two numerators at the end.

       k   a   b   m   U   V   A   B   C   D   E

       0   0   0   2   0   -20000   2   2   2   0   0

       1   0   1   16   -167   -167   36   36   36   40   40

       2   0   5   2   -20000   -1000   0   0   0   2   2

       3   0   6   16   716   592   44   44   44   40   40

       4   0   10   12   -107   111   36   36   36   36   36

       5   0   11   48   -575   -538   96   96   96   96   96

       6   1   1   8   0   0   36   36   32   36   32

       7   1   2   24   111   111   146   146   150   144   148

       8   1   6   8   -1000   -1000   46   44   48   44   48

       9   1   7   24   -889   -889   152   154   150   156   152

       10   1   10   48   541   592   360   360   360   360   360

       11   1   11   48   666   666   236   240   240   240   240

       12   1   12   144   89   100   724   720   720   720   720

       13   10   10   3   0   0   18   18   18   18   18

       14   10   11   24   250   250   144   144   144   144   144

       15   10   15   6   213   111   54   54   54   54   54

       16   10   16   48   -400   -470   288   288   288   288   288

       17   11   11   12   0   0   26   24   24   24   24

       18   11   12   36   -167   -167   142   144   144   144   144

       19   11   16   24   -1000   -1000   96   96   96   96   96

       20   11   17   72   246   239   288   288   288   288   288

## Appendix C   Five residual classes

### Arrays and directional prices

       ID   Rows   7R   7S

       A   01334 / 23222 / 33221 / 32222 / 32222   42280   42560

       B   02234 / 23321 / 32222 / 32222 / 32222   40600   42560

       C   02333 / 23222 / 32222 / 32222 / 32222   42000   42000

       D   11333 / 14222 / 32222 / 32222 / 32222   41160   41160

       E   12233 / 13322 / 32222 / 32222 / 32222   35000   40600

### Maximizing permutations and orbit evaluations

       ID   π   N   U·B   V·B

       A   41023   2390   101326   65910

       B   41023   2364   103522   68062

       C   21034   1944   103522   68062

       D   21034   2284   57990   101026

       E   31024   1864   57990   101026

Each orbit column sums to 55×54=2970 by the total width. The size 2970 of the far region follows from a separate calculation.

Use the row and column order shown. The five digits of π give the selected column from row zero onward. Use U for A through C and V for D and E. The smallest excess over 101000 is 26, making exact integer evaluation useful here.

## Appendix D1   Excluding difference 98

Under Section 45, k=98 implies τ=19, δ=0 and S=4. Exactly one of the twenty vertices with p=q=1 misses colour b. Its indicator is ω=pq−bpq. The integer uₓ=Σxω is the value of x there.

Count x at b=0. When s=0 a direct check of Q=0 leaves only zero and five for x. At s=1 only four contributes, by Section 45. The contribution at s=2 is uₓ. Since b=5 forces x=0, the total is also Σ(x−bx).

    5nₓ + 4kₓ + uₓ = 2700−2200 = 500 .

    20nₓ + 12kₓ + Sₓ = 1800 .

    5nₓ = 300 + 3uₓ − Sₓ .

At ω=1 the two small cells use two positions, so x≤3. If x=3 that vertex alone contributes six residual ordered pairs, exceeding S=4. Thus uₓ is zero, one or two.

    Sₓ ≡ 3uₓ (mod 5) ∈ {0,3,1} .

The argument applies to y as well. Section 46 requires exactly one of Sₓ and Sᵧ to be four, a contradiction. The Lean proof uses the equivalent bound for this step, 4uₓ≤6+Sₓ.

## Appendix D2   Limits of the seven-cell census

After excluding (0,19), all 27 remaining parameter pairs in Section 45 admit the following integer census. Order the cells x,y,p,q,a,b,c with widths v=(10,10,1,1,11,11,11). Assign a nonnegative integer multiplicity m(u) to each nonnegative integral vector of sum five with p,q≤1.

    Σm(u)=2970 ,     Σm(u)uᵢ=270vᵢ .

    Σm(u)uᵢ(uⱼ−[i=j])=20vᵢ(vⱼ−[i=j]) .

In addition require common block sizes 110,110,110−δ, the identity Σm(u)bpq=τ and total purity 1000 across the two colourings. All these cases have integer solutions. See D4 for the obstruction at δ=3 in the graph.

       δ   τ   M   M′   k

       0   0–18   500   500   60–96

       0   20   500   500   100

       3   0   500   500   60

       3   1–5   499   501   62–70

       4   0   500   500   60

One split of the total is shown for each parameter pair, with no uniqueness claim. Integer programming located the multiplicities recorded in endpoint.json. Verification uses integer arithmetic and requires no solver.

## Appendix D3   A census to check by hand

Take δ=0 and τ=20. Each seven-digit string gives a type in the stated order. Unlisted types have multiplicity zero.

       u   m   u   m   u   m

       0000005   110   0110111   100   1010111   100

       0000050   110   0401000   25   1100111   2000

       0000500   110   0410000   25   4001000   25

       0011111   20   0500000   60   4010000   25

       0101111   100   1001111   100   5000000   60

For x there are sixty rows of multiplicity five in that cell and fifty rows with four positions there. The remaining rows meeting x use a single position.

    Σx=60·5+50·4+2·100+2000=2700 .

    Σφ(x)=60·20+50·12=1800 ,     Σxp=25·4+100=200 .

There are 330+120=450 vertices pure on both sides. Each of the four types with multiplicity 25 is pure on just one side, two types per side. Both totals reach 500 and the symmetric difference is 100.

This census assigns neither the five actual neighbours of a far vertex nor any edges within the far region. It shows that excluding total 1000 requires conditions outside this model.

## Appendix D4   Returning to the graph

The support bound 58 in Section 44A suffices to rule out total 1001. The stronger mod-five support bound of study 581 excludes six of the certificates in Appendix D2 at graph level even though they pass every listed moment test. All six have δ=3.

For the vector d₀ of Section 44A the mod-five support equals its ordinary support, since each coordinate has absolute value at most four. If δᵢ+δⱼ is positive, the square sum is positive. Lemma S587.lower from study 587 applies Code.minimum to precisely this colour difference.

    90 ≤ |supp(d₀)| ≤ Σd₀² = 25(δᵢ+δⱼ) .

    δᵢ+δⱼ = 0    or    δᵢ+δⱼ ≥ 4 .

For L equal to 100 or 101, Section 44B already gives two zeros. Pair either with the third colour to exclude deficit three. Only (0,0,0) and (0,0,4) remain at graph level up to permutation.

At L=100 the latter case forces k=60. Thus a difference above 60 requires all three common classes to be saturated. See Support609.onlyTwo and Support609.allFull in P609.lean. This test supplies no graph realization for the 21 parameter pairs left at this stage.
