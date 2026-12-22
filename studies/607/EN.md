# 607　Four-cell exchanges and shared colour classes

Zijia Zhang　·　2026-12-23　·　Working paper, not peer reviewed. Directed by the author with research, proof and writing assistance from ChatGPT.

### Quadratic bounds and the entire lower boundary for nonnegative weights

Fix a pentagon in a hypothetical Moore graph of degree 57 and diameter two. Compare two assignments constant along rim edges and balanced in every group. Write M and M′ for their monochromatic far counts. A class is shared if a colour in each assignment picks out exactly the same set of rim vertices.

> **One shared class and M+M′≥1021 force a unique relabelling. With precisely two split rows, the total losses for exchange widths one through five are at least 80, 136, 168, 176 and 190, respectively.**

Lean proves these assertions. Keeping the other three colours in a second moment model gives the stronger integer bounds 97, 147, 173, 187 and 200 by exact rational certificates. A separate checker verifies that refinement.

## 01   How much loss can an exchange hide?

Two obstructions arise when comparing assignments at the same pentagon. One concerns the distribution of a single old colour among new ones. The other requires the destinations of all old colours to coexist at each far vertex. This second requirement is already visible in the smallest nontrivial change.

Suppose four of the positions in a monochromatic old row go to one new class and the fifth to another. The old side pays nothing. The new side sees a four and a singleton, hence twelve ordered repetitions. Changing the four to a three leaves only eight repetitions, but the pair must occur in another cell. This changes the space available to the second old class.

We charge both sides at the same vertex. A first application leaves only width one when just two rows split and M+M′≥965. The more detailed bounds below lower this threshold.

## 02   The graph and its pentagon

Let G be a simple undirected graph on 3250 vertices. Its adjacency matrix A has zero diagonal and row sums 57. Our graph hypothesis is the following identity, with J the all-ones matrix.

    A² + A = 56I + J .

Adjacent vertices have no common neighbour. Distinct nonadjacent vertices have a unique one. Triangles and quadrangles are consequently absent. Neighbours of C outside the cycle form the rim R in five groups of 55 according to their neighbour on C. The remaining 2970 vertices form F. We use the same symbols for sets and indicators.

    AC = 2C + R ,      AR = 50C − 3R + 5 .

Multiply the first identity by A and eliminate A² to get the second. A rim vertex thus has two neighbours on R and 54 on F. A vertex in F sees exactly one neighbour in each group. Those five positions constitute a row of observations.

## 03   Colours and units of account

Colour R with five colours, exactly eleven of each per group, preserving colour across every edge within R. Let Wᵢ consist of the 55 points of colour i. A far vertex belongs to Pᵢ when all its positions have colour i. All remaining far vertices belong to the mixed set Q. This convention determines the far labels uniquely.

    M = Σᵢ |Pᵢ| ,    δᵢ = 110 − |Pᵢ| ,    D = 550 − M .

Use primes for a second assignment with the same pentagon. Let rᵢ agree with AWᵢ on F and vanish elsewhere. Put φ(t)=t(t−1) and obtain f by setting the value at five to zero.

       t   0   1   2   3   4   5

       φ   0   0   2   6   12   20

       f   0   0   2   6   12   0

Fees become losses after division by twenty. The distinction matters particularly on a monochromatic row.

## 04   Contraction on stable sets

Call a subset U of the rim stable when it is a union of connected components of the induced rim graph. Colour classes and their intersections are stable. Write N=|U|. On R one has AU=2U. Write c₀ through c₄ for the values on C. They sum to N.

Compute A²U at cycle vertex i. The two incident cycle edges contribute the two neighbouring values of c. Its rim group contributes 2cᵢ. The graph identity gives N−cᵢ for the same quantity. Hence

    3cᵢ + cᵢ₋₁ + cᵢ₊₁ = N .

Indices are cyclic. Subtract the constant solution N/5. At a point of positive maximum absolute deviation the central term would be too large for its neighbours to cancel. Every cᵢ is therefore N/5. This nonnegative integer is the width of U.

## 05   Extracting the far moments

For a stable set U of width m, put t=AU on F and zero elsewhere. Counting 54 far neighbours of each point of U gives the first moment. The second moment follows from the inner product.

    Σ t = 270m ,     ⟨AU,AU⟩ = 54·5m + 25m² .

Here we used ⟨U,AU⟩=2|U|. Remove 5m² from C and 4·5m from R, then subtract the first moment. This yields

    Σ φ(t) = 20m(m−1) .

The union of disjoint stable sets is stable. Subtracting their separate identities from the identity for the union gives the cross moment Σtu=20mn for widths m and n.

At m=11 each vertex in Pᵢ accounts for twenty ordered pairs. Thus Σ f(rᵢ)=20δᵢ. In particular δᵢ is nonnegative. All pair counts here are ordered.

## 06   Why small cells need a height cap

First and second moments constrain totals. To control multiplicity within a row, fix a far vertex w and its t neighbours in a stable set U. At each such neighbour take the centre itself and its two neighbours on the rim. Stability keeps all of these triples inside U.

Two adjacent centres would give a triangle with w. Centres with a common rim neighbour would give a quadrangle through w. Thus the triples are disjoint.

    3t ≤ 5m ,       t ≤ min(5, ⌊5m/3⌋) .

Width one permits zero or one. Width two permits at most three. At width three the cap is exactly five and attaining it uses all fifteen points. Our supplementary computations impose only the displayed cap. They do not require that every fifteen-point set actually admits such triples. Dropping geometric restrictions enlarges the feasible set for a lower bound.

## 07   From classes to intersections

Write Uᵢⱼ for the intersection of Wᵢ and W′ⱼ, of width mᵢⱼ. Every row and column sums to eleven. If a row contains an eleven, all its other entries vanish and the corresponding column has the same property. The two classes then coincide on R and determine identical monochromatic blocks on F.

A split row contains no eleven. Write h for the number of split rows. Intact rows and columns come in pairs, so there are also h split columns. A split row can have positive entries only in split columns, giving support at most h.

    h ∈ {0, 2, 3, 4, 5} .

At h=0 the unique eleven in each row gives the permutation. At h=1 the sole remaining row and column must intersect in width eleven, a contradiction. We distinguish rows of this width matrix from observation rows indexed by far vertices.

## 08   The two charges of one intersection

Fix i and j. Abbreviate their width to m and put d=11−m. At each far vertex write r and s for the multiplicities of these colours and t for the number of positions satisfying both colour constraints. The two residual sets each have width d and are disjoint from the intersection.

    Σ t(r−t) = Σ t(s−t) = 20md .

When r=5 every position already belongs to the old class, so s=t. Similarly s=5 forces r=t. Below five the fees are ordinary quadratics. Treating the exceptional faces separately avoids a uniform error term on every row.

For nonnegative coefficients a and b define the test H. It credits products between the common part and the residuals and debits repetitions inside the intersection and inside the residuals.

    H = 4t(r+s−2t) − aφ(t) − b[φ(r−t)+φ(s−t)] .

## 09   Every condition for a single cell

We seek H≤2[f(r)+f(s)]. If both sides are below five, use φ(r)=2t(r−t)+φ(t)+φ(r−t) and its counterpart. Two fives require a≥0. It remains to examine r=5 and s=t below five, together with the transpose.

       t   4t(5−t)   2φ(t)   φ(t)   φ(5−t)

       0   0   0   0   20

       1   16   0   0   12

       2   24   4   2   6

       3   24   12   6   2

       4   16   24   12   0

For real coefficients t=1 requires only b≥4/3. We work with integer coefficients in this test, so this becomes b≥2. Two more restrictions come from the next two positive multiplicities.

    a ≥ 0 ,   b ≥ 2 ,   a+3b ≥ 10 ,   3a+b ≥ 6 .

Substitution proves necessity and the face estimates prove sufficiency. The integer rounding is essential when describing the optimality claim.

## 10   Why three coefficient pairs suffice

Put U=φ(m) and V=2φ(d). For fixed m, maximizing the total lower bound amounts to minimizing aU+bV. Three pairs govern the integer feasible set of the preceding section.

       a   b   aU+bV

       0   6   6V

       1   3   U+3V

       4   2   4U+2V

When U≥3V write the objective as a(U−3V)+(3a+b)V. When V≥3U use b(V−3U)+(a+3b)U. The first is at least 6V and the second at least 2V+4U.

In the middle region multiply the slacks of the two oblique constraints by 3U−V and 3V−U, respectively. Their sum is eight times the objective gap. When both multipliers are positive, equality requires both constraints tight, giving (1,3).

    (3a+b−6)(3U−V) + (a+3b−10)(3V−U) = 8(aU+bV−U−3V) .

## 11   A pair of wide intersections

Sum over far vertices and cancel twenty. The cost of one cell is the sum of its two colour deficits. We obtain

    2(δᵢ+δ′ⱼ) ≥ 8md − aφ(m) − 2bφ(d) .

       m   d   a   b   δᵢ+δ′ⱼ ≥

       6   5   1   3   45

       7   4   1   3   55

       8   3   0   6   60

       9   2   0   6   60

       10   1   0   6   40

Call a cell wide when its width lies between six and ten. No row or column can contain two of them. Two wide cells therefore have disjoint indices on each side, so their costs can be added.

Two wide cells imply D+D′≥80. If one has width below ten the bound rises to 85. If both do it rises to 90. In particular there is at most one wide cell anywhere in the matrix when the total count exceeds 1020.

## 12   Closure when two rows split

Suppose h=2. Delete the three intact rows and their columns. Choose a largest cell of the remaining square as its upper left corner. All margins are eleven and both entries of each row must be positive. This forces a unique shape.

           j   l

       i   m   d

       k   d   m

    m+d=11 ,      6≤m≤10 ,      1≤d≤5 .

The argument also applies at larger h whenever two rows and columns have this shape. The four widths exhaust their margins, leaving no positive intersection with the outside.

Width zero means the cell is empty, so every far multiplicity there vanishes. Lean derives this from 3t≤5m and nonnegativity. Closure thus holds at every vertex, stronger than an identity of averages.

## 13   Both directions in the same row

Write x, y, p and q for the upper left, lower right, upper right and lower left multiplicities. These are nonnegative integers of total at most five. Write r and u for the old colour counts, s and v for the new ones.

    r=x+p ,     u=y+q ,     s=x+q ,     v=y+p .

    r+u = s+v ≤ 5 .

If r=5 then u=0, hence y=q=0. The new counts are x and 5−x. The other three extreme cases follow by simultaneously interchanging rows and columns or by transposition. Row types at different far vertices need not be independently realizable.

For example, with x=3 and p=2 both old charges are zero. The triple on the new side gives six ordered pairs, and the pair gives two more. Retaining only the two margins of the upper left cell misses those last two pairs.

## 14   A test on the square

Indicate the coefficients of the single-cell test H by subscripts. Apply the following expression to each diagonal cell and add the results.

    T(r,s,t) = Hₐᵦ(r,s,t) + H₀₀(r,s,t) − 4[f(r)+f(s)] .

    T(r,s,x) + T(u,v,y) ≤ 0 .

The second line is our objective. Either individual term may be positive. Substitution of the four residuals separates the two diagonal and the two off-diagonal repetitions.

    8(x+y)(p+q) − a[φ(x)+φ(y)] − 2b[φ(p)+φ(q)]

    − 4[f(x+p)+f(y+q)+f(x+q)+f(y+p)] .

The cross term in the first line sums to 8·80md. Interchanging the assignments swaps p and q, leaving the test unchanged. This is why one set of coefficients serves both directions.

## 15   One extreme face represents four

When r and s are both below five, expansion of φ gives the identity

    T(r,s,t) = −(8+a)φ(t) − (4+b)[φ(r−t)+φ(s−t)] .

Thus nonnegative a and b suffice if all four colour counts are less than five. Otherwise symmetry lets us take r=5. Put t=x and check that T(5,t,t)+T(0,5−t,0) is nonpositive.

       t   8t(5−t)   4[f(t)+f(5−t)]   φ(t)   2φ(5−t)

       0   0   0   0   40

       1   32   48   0   24

       2   48   32   2   12

       3   48   32   6   4

       4   32   48   12   0

       5   0   0   20   0

The endpoints give nonnegativity. The second and fifth rows are automatic. The two middle rows give the remaining sides of the exact feasible region.

    a ≥ 0 ,     b ≥ 0 ,     a+6b ≥ 8 ,     3a+2b ≥ 8 .

## 16   The joint cost theorem

Let E be the sum of deficits of the two old and two new classes involved in the exchange. Sum the two T terms over all far vertices using the stable-set moments. The two diagonal widths are m, the off-diagonal widths d, and there are four cross products.

    0 ≥ 640md − 40aφ(m) − 80bφ(d) − 80E .

    E ≥ 8md − aφ(m)/2 − bφ(d) .

The three vertices of the coefficient region are (0,4), (2,1) and (8,0). The last replaces the penalty on φ(d) by a penalty on φ(m). Since m≥d, the first is at least as good.

> **Every closed square satisfies E≥8md−min{4φ(d),φ(m)+φ(d)}, regardless of further splitting outside the square. Nonnegative deficits elsewhere give the same bound for D+D′.**

## 17   Evaluating all five widths

Call the two relevant coefficient pairs A and B. The table displays both bounds before taking their maximum, so the controlling term is explicit. The last column subtracts the stronger lower bound from 1100.

       d   m   8md   A   B   M+M′ ≤

       1   10   80   80   −10   1020

       2   9   144   136   70   964

       3   8   192   168   130   932

       4   7   224   176   170   924

       5   6   240   160   190   910

From the third row to the fourth the cross term increases by 32 and the off-diagonal penalty increases by 24, a net gain of just eight. Continuing with A in the fifth row would weaken the result. The two widths are close there, so B divides the penalty between them.

For example a total of 965 already violates the second row. With h=2 only two off-diagonal cells of width one survive. This does not assert that the exchange occurs.

## 18   Equality and stability row by row

Let σ be the negative of the sum of the two T terms. The pointwise proof makes it nonnegative at every vertex. For given coefficients let E₀ be the bound in Section 16. The total slack is exact.

    Σ σ = 80(E−E₀) .

If E=E₀ every far vertex must attain equality. On ordinary rows Section 15 forces all four cell counts to be zero or one. When the old count r is five the following slacks result. The other faces follow by symmetry.

       t   0   1   2   3   4   5

       A   160   112   32   0   16   0

       B   40   40   0   0   40   40

Consequently at most 5(E−E₀) extreme rows violate the contact condition under A and at most 2(E−E₀) do so under B. Count each row once even if both sides are monochromatic.

## 19   Recovering multiplicities at equality

For d≤4 use A. The allowed extreme rows either lie entirely in a diagonal cell or have three diagonal and two adjacent off-diagonal positions. Ordinary rows supply no ordered pairs within a cell. Let N count the three-plus-two rows and L the pure diagonal rows.

    2N = 40φ(d) ,       20L+6N = 40φ(m) .

       d   N   L   N+L

       1   0   180   180

       2   40   132   172

       3   120   76   196

       4   240   12   252

Each off-diagonal cell separately contributes 20φ(d), so each accounts for N/2 rows. L is the sum across both diagonal cells. Treating it as a per-cell count would double the number of retained common monochromatic vertices.

For d=5 use B. Let n and k count diagonal triples and pairs. Solving 6n+2k=1200 and 2n+6k=800 gives n=175 and k=75.

## 20   From two split rows to three

Assume now that M+M′≥1021 and some row splits. Section 17 rules out h=2. If h=3 we first show that no split row contains a ten. Suppose old class i contains a ten and a one. By Section 11 all entries in the other split rows are at most five.

Among the three split columns one must have zero in row i. It also has zero in all intact rows. The remaining two split rows contribute at most five each, contradicting the column sum of eleven.

The formal proof avoids renumbering active columns. Another split row needs at least three positive entries because each is at most five. Each of their columns forces a positive entry in row i. Thus row i has at least three positive entries, incompatible with a ten and a one.

## 21   Importing the one-row estimates

To combine h=3 and h=4 we recall the fee used in study 606. Fix an old colour i, let r be its multiplicity and let tⱼ count its positions going to new colour j. Put c=φ(r)−Σφ(tⱼ). At a far vertex the directed fee gᵢ on the old side has the following values.

           r<5   r=5, max tⱼ<5   max tⱼ=5

       gᵢ   c   2Σφ(tⱼ)   0

If both sides are mixed, c is at most the repetition fee on its side. If only one is monochromatic, all reverse c terms vanish and the monochromatic side pays twice the opposite fee. If both are monochromatic every fee vanishes. Let Kᵢ be twenty times the sum of gᵢ, and define its reverse analogously. Thus

    Σᵢ Kᵢ + Σⱼ K′ⱼ ≤ 800(D+D′) .

The extra factor of twenty matches the integer units of the earlier Lean modules.

## 22   Thresholds for three and four rows

We use two previously formalized estimates. A split row with support at most four has Kᵢ≥8000. If its support is at most three and no cell exceeds nine, Kᵢ≥11000. The first estimate is Boundary606.low and the second is Plain606.row.

To see how the bounds enter, keep the assumption that the total exceeds 1020. When h=3, Section 20 removes tens, giving at least 33000 on each side. When h=4 we get at least 32000 on each side. Intact rows contribute no negative fee.

    64000 ≤ Σ K + Σ K′ ≤ 800(D+D′) ≤ 63200 .

This is impossible. In the case h=3 one cannot claim an unconditional loss of at least 83 from this calculation, since removal of tens assumed a loss below eighty. The common conclusion of the contradiction is a loss of at least eighty.

## 23   Rigidity with a shared class

> **Theorem. Suppose the assignments share an entire rim class. If M+M′≥1021 there is a unique permutation matching all rim classes and monochromatic far blocks. The mixed sets agree and M=M′.**

Proof. A shared class gives a width eleven, hence h≤4. Any split forces h≥2. The joint cost theorem excludes two rows and the previous section excludes three and four. Thus h=0. For each old class take the unique column with width eleven. Column sums prevent two old classes from taking the same column. Reversing the selection gives the inverse permutation.

The matched rim set determines every far vertex of that monochromatic class. The block unions coincide, hence their complements inside F agree. Uniqueness also follows directly from nonemptiness and pairwise disjointness of the rim classes.

## 24   What the high interval allows

The previous study gives M+M′≤1026 for inequivalent assignments independently of the intersection pattern. Together the results imply that every inequivalent example of total 1021 through 1026 must split all five rows and all five columns. At most one cell can reach six.

For example, if each side has 511 monochromatic far vertices, finding one complete common rim class forces all other four classes to match in pairs. With counts 510 and 511, a shared class would force equal counts. Such an asymmetric pair cannot share a class.

The class in the theorem consists of all 55 rim points. An observation on a single group becomes sufficient when stability is available, since Section 4 then propagates an intersection size of eleven to every group.

## 25   Why study a rational relaxation?

Now fix h=2 and ask how much the joint cost theorem can be strengthened. Retaining only four-cell moments leads to nonnegative weights on row types. Any actual graph gives integer weights. Allowing rational weights and ignoring adjacency between different rows can only decrease the minimum fee.

We consider more than D+D′. For nonnegative u and v take the objective uD+vD′. Giving extra weight to one side tests, for example, whether the second assignment can retain many blocks when the first is nearly saturated.

Three models retain the square alone, then the minimum fee on the remaining positions, then full second moments of the three unchanged classes. Each model gives the entire lower boundary for nonnegative weights, independently of any preselected set of slopes.

## 26   Models zero and one

In model zero the types (x,y,p,q) have sum at most five, with 3p and 3q at most 5d. The old and new fees are the following expressions. Only the four indices involved in the exchange contribute.

    A = f(x+p)+f(y+q) ,      B = f(x+q)+f(y+p) .

Model one sets n=5−x−y−p−q, the number of positions for the three unchanged colours. With n≤3 distinct colours can avoid a fee. At n=4 repetition is unavoidable. The cheapest distribution is two, one, one and costs two. At n=5 a monochromatic block is permitted and the cost drops to zero again.

    A₁=A+2·1[n=4] ,       B₁=B+2·1[n=4] .

Here the cheapest completions of individual rows need not jointly satisfy the global moments of the unchanged classes. This leaves room for a further tightening.

## 27   Model two and symmetrization

Write a,b,c for the remaining multiplicities with a+b+c=n. Add f(a)+f(b)+f(c) to both A and B. Since these classes all have width eleven, we may permute them simultaneously. Another symmetry simultaneously interchanges both pairs of active colours.

    (x,y,p,q) ↦ (y,x,q,p) .

This operation preserves A and B separately. Swapping p and q alone interchanges the fees. It reflects the feasible region but cannot be used to merge rows under an asymmetric objective.

Take a≥b≥c and a quadruple lexicographically no greater than its image. The weight at a representative is total orbit mass. Conversely, distributing it uniformly over the orbit recovers symmetric coordinates and preserves both fees.

## 28   The ten constraints

Arrange the observables of each type into a column L in the order below. The right side b prescribes totals over 2970 rows. The first two models use the first nine entries and model two uses all ten.

       k   Lₖ   bₖ

       0   1   2970

       1   x+y   540m

       2   p+q   540d

       3   φ(x)+φ(y)   40φ(m)

       4   φ(p)+φ(q)   40φ(d)

       5   xy   20m²

       6   pq   20d²

       7   xp+yq   40md

       8   xq+yp   40md

       9   φ(a)+φ(b)+φ(c)   6600

Coordinates seven and eight record cross products in the old and new directions separately. Merging them could allow excess old cross products and change a weighted optimum. Coordinate nine comes from three unchanged classes of width eleven, each contributing 2200.

## 29   Recovering the omitted moments

In the symmetrized distribution the first nine coordinates recover all first and second moments of the four active cells. Their complement n is determined. For any active cell t of width w the three other active widths sum to 22−w.

    Σ tn = 4·270w − 20w(w−1) − 20w(22−w) = 660w .

Sharing this among three classes gives 220w apiece, exactly 20·11w. Likewise Σn=8910 gives first moment 2970 per unchanged class. Coordinate nine sets each falling second moment to 2200.

    Σ φ(n) = 20·33·32 ,       Σ ab = (20·33·32−6600)/6 = 2420 .

The first formula follows by expanding n=5−x−y−p−q. This recovers the three remaining cross products. The conclusion concerns symmetrized rational distributions. Averaging need not preserve integral weights.

## 30   Checking an optimum row by row

For weights u and v assign a mass Xρ to each row type ρ. With Aρ and Bρ the fees at the chosen level, put cρ=uAρ+vBρ. The primal constraints and the certificate are

    X ≥ 0 ,      Σ Xρ Lρ = b ,      Lρ·Y ≤ cρ   (∀ρ) .

The entries of Y may be negative. Sum the equalities with their multipliers and the inequalities with nonnegative row masses.

    b·Y ≤ Σ Xρ cρ = 20(uD₀+vD′₀) .

Here D₀,D′₀ denote the fees retained at the chosen level divided by twenty. If every positive-mass row makes its inequality tight, the two certificates give an exact optimum. The argument does not depend on a floating point solver being correct.

The archive includes a candidate generator. Independent checking needs only the Python standard library and its fraction arithmetic.

## 31   One certificate by hand

Take d=1, model two, equal weights. Read the digits in the order x,y,p,q,a,b,c. The masses sum to 2970. The final columns give per-row fees.

       ρ   X   A   B

       0000221   5   4   4

       0000500   329   0   0

       0101111   360   2   0

       0110111   200/3   0   2

       0410000   220/3   12   0

       0500000   136   0   0

       1100111   1980   0   0

       1111100   20   4   4

    Y = (10,−50/9,−70/9,8/9,0,10/9,20/9,16/3,16/3,−1/2) .

For example coordinate nine of 0000221 is four. Thus L·Y=10−2=8, equal to its combined fee. The two deficits sum from the table to 85 and 35/3 individually. The other 51 zero-mass rows still require the dual check. Without it the table only proves feasibility.

## 32   A finite proof for all weights

Plot the two fees of each feasible certificate after division by twenty. Reflect the points, sort by increasing first coordinate and remove dominated points and points interior to the lower hull. At each end of the chain one coordinate is zero.

For neighbours (a,b) and (x,y), choose the normal (u,v) proportional to (b−y,x−a), scaled to coprime positive integers. Check its dual certificate, requiring equality at both endpoints.

    ua+vb = ux+vy = b₀·Y / 20 .

Here b₀ is the moment right-hand side. Every rational convex combination of neighbours is feasible. At a vertex the adjacent normals control their nonnegative cone. At the two ends include coordinate nonnegativity. This covers all nonnegative weights, including irrational ones.

## 33   Comparing the three models

The table gives exact rational lower bounds for equal weights and the ceiling at the last level. The last column bounds the total monochromatic count when h=2.

       d   L₀   L₁   L₂   ⌈L₂⌉   M+M′ ≤

       1   80   284/3   290/3   97   1003

       2   136   416/3   440/3   147   953

       3   168   168   345/2   173   927

       4   176   560/3   560/3   187   913

       5   190   200   200   200   900

Level zero agrees exactly with Section 17. Each entry has both a feasible solution and a dual bound, so the retained conditions alone cannot improve that total loss bound. The third row shows that cheapest completion need not capture all available information from the unchanged colours.

The first row extends the range allowing only width one down to 954 and up to 1003. At 1004 even this two-row exchange is impossible.

## 34   Complete chains at level two

Let A and B denote the two deficits in this section. We list the left endpoint and the first interior corner. Other vertices are obtained by interchanging coordinates. When there is no interior corner the endpoints are joined directly.

       d   A₀   B₀   A₁   B₁   min(9A+7B)

       1   0   100   35/3   85   700

       2   0   160   140/3   100   1120

       3   0   180   105/4   585/4   1260

       4   0   560/3   —   —   3920/3

       5   0   200   —   —   1400

For the first three rows the initial normal is (9,7), the middle normal (1,1) and the final normal (7,9). Holding the weight of B at one and increasing that of A from one, the only interior switch occurs at 9/7.

For example at width one with actual D=2 the inequality 9D+7D′≥700 gives D′≥98. The equal-weight bound alone gives only 95.

## 35   Scope and reproduction

The core proof starts with FromRim.LocalData and a common pentagon. Fan607 and Hinge607 treat a single intersection. Box607 and Closure607 establish closure. Joint607 and Edge607 prove the joint inequalities and equality conditions. Sparse607 handles three and four rows. The final entries are comparison and frontier in P607.

Run sh replay.sh with Lean 4.19.0. New modules and the full dependency list appear separately. The axiom output exposes placeholder proofs. The formalization excludes the inversion in Section 19 and the linear programs from Section 25 onward.

Run python check.py for moments, dual inequalities, hulls and the certificates underlying the tabulated optima. The appendix prints representative independent normals and endpoints. Realizability, compatibility across pentagons and existence at degree 57 remain unresolved by these bounds.

## Certificate 01   Width 1, model 0

### Weights (3, 2) and minimum 200

Among 33 representative types, 12 are tight. The smallest positive slack is 10. Positive masses appear in lexical order. The last column gives their contributions to the objective after division by twenty.

       ρ   X   A   B   L·Y   X(L·Y)/20

       0000   290   0   0   0   0

       0100   220   0   0   0   0

       0101   140   2   0   6   42

       0110   140   0   2   4   28

       0500   180   0   0   0   0

       1100   1760   0   0   0   0

       1101   220   2   2   10   110

       1111   20   4   4   20   20

    ΣX = 2970 ,      (ΣXA, ΣXB)/20 = (40, 40) .

### Dual multipliers in moment order

       Y0   Y1   Y2   Y3   Y4

       0   0   0   0   0

       Y5   Y6   Y7   Y8   —

       0   0   6   4   —

    b·Y = 4000 ,     3 × (40) + 2 × (40) = 200 .

The same supporting line passes through (0, 100) and (40, 40). Any rational mixture of the endpoint masses is feasible, with linear cost on the segment.

## Certificate 02   Width 1, model 0

### Weights (2, 1) and minimum 100

Among 33 representative types, 8 are tight. The smallest positive slack is 1. Positive masses appear in lexical order. The last column gives their contributions to the objective after division by twenty.

       ρ   X   A   B   L·Y   X(L·Y)/20

       0000   330   0   0   0   0

       0011   20   0   0   0   0

       0110   400   0   2   2   40

       0401   100   0   12   12   60

       0500   120   0   0   0   0

       1100   2000   0   0   0   0

    ΣX = 2970 ,      (ΣXA, ΣXB)/20 = (0, 100) .

### Dual multipliers in moment order

       Y0   Y1   Y2   Y3   Y4

       0   0   0   0   0

       Y5   Y6   Y7   Y8   —

       0   0   3   2   —

    b·Y = 2000 ,     2 × (0) + 1 × (100) = 100 .

This solution supplies a vertex of the chain. Reflection gives (100, 0). At the corner the supporting lines meet. Verification keeps both directed cross moments.

## Certificate 03   Width 1, model 1

### Weights (1, 1) and minimum 284/3

Among 33 representative types, 9 are tight. The smallest positive slack is 4/3. Positive masses appear in lexical order. The last column gives their contributions to the objective after division by twenty.

       ρ   X   A   B   L·Y   X(L·Y)/20

       0000   334   0   0   0   0

       0101   360   2   0   2   36

       0110   200/3   0   2   2   20/3

       0410   220/3   12   0   12   44

       0500   136   0   0   0   0

       1100   1980   0   0   0   0

       1111   20   4   4   8   8

    ΣX = 2970 ,      (ΣXA, ΣXB)/20 = (84, 32/3) .

### Dual multipliers in moment order

       Y0   Y1   Y2   Y3   Y4

       0   4/3   -8/3   -1/3   0

       Y5   Y6   Y7   Y8   —

       -8/3   0   10/3   10/3   —

    b·Y = 5680/3 ,     1 × (84) + 1 × (32/3) = 284/3 .

The same supporting line passes through (32/3, 84) and (84, 32/3). Any rational mixture of the endpoint masses is feasible, with linear cost on the segment.

## Certificate 04   Width 1, model 1

### Weights (3, 2) and minimum 200

Among 33 representative types, 10 are tight. The smallest positive slack is 10. Positive masses appear in lexical order. The last column gives their contributions to the objective after division by twenty.

       ρ   X   A   B   L·Y   X(L·Y)/20

       0000   334   0   0   0   0

       0101   200/3   2   0   6   20

       0110   360   0   2   4   72

       0401   220/3   0   12   24   88

       0500   136   0   0   0   0

       1100   1980   0   0   0   0

       1111   20   4   4   20   20

    ΣX = 2970 ,      (ΣXA, ΣXB)/20 = (32/3, 84) .

### Dual multipliers in moment order

       Y0   Y1   Y2   Y3   Y4

       0   0   0   0   0

       Y5   Y6   Y7   Y8   —

       0   0   6   4   —

    b·Y = 4000 ,     3 × (32/3) + 2 × (84) = 200 .

The same supporting line passes through (0, 100) and (32/3, 84). Any rational mixture of the endpoint masses is feasible, with linear cost on the segment.

## Certificate 05   Width 1, model 1

### Weights (2, 1) and minimum 100

Among 33 representative types, 7 are tight. The smallest positive slack is 4/3. Positive masses appear in lexical order. The last column gives their contributions to the objective after division by twenty.

       ρ   X   A   B   L·Y   X(L·Y)/20

       0000   330   0   0   0   0

       0011   20   0   0   0   0

       0110   400   0   2   2   40

       0401   100   0   12   12   60

       0500   120   0   0   0   0

       1100   2000   0   0   0   0

    ΣX = 2970 ,      (ΣXA, ΣXB)/20 = (0, 100) .

### Dual multipliers in moment order

       Y0   Y1   Y2   Y3   Y4

       0   0   4/3   0   0

       Y5   Y6   Y7   Y8   —

       0   -8/3   8/3   2/3   —

    b·Y = 2000 ,     2 × (0) + 1 × (100) = 100 .

This solution supplies a vertex of the chain. Reflection gives (100, 0). At the corner the supporting lines meet. Verification keeps both directed cross moments.

## Certificate 06   Width 1, model 2

### Weights (1, 1) and minimum 290/3

Among 59 representative types, 10 are tight. The smallest positive slack is 5/9. Positive masses appear in lexical order. The last column gives their contributions to the objective after division by twenty.

       ρ   X   A   B   L·Y   X(L·Y)/20

       0000221   5   4   4   8   2

       0000500   329   0   0   0   0

       0101111   360   2   0   2   36

       0110111   200/3   0   2   2   20/3

       0410000   220/3   12   0   12   44

       0500000   136   0   0   0   0

       1100111   1980   0   0   0   0

       1111100   20   4   4   8   8

    ΣX = 2970 ,      (ΣXA, ΣXB)/20 = (85, 35/3) .

### Dual multipliers in moment order

       Y0   Y1   Y2   Y3   Y4

       10   -50/9   -70/9   8/9   0

       Y5   Y6   Y7   Y8   Y9

       10/9   20/9   16/3   16/3   -1/2

    b·Y = 5800/3 ,     1 × (85) + 1 × (35/3) = 290/3 .

The same supporting line passes through (35/3, 85) and (85, 35/3). Any rational mixture of the endpoint masses is feasible, with linear cost on the segment.

## Certificate 07   Width 1, model 2

### Weights (9, 7) and minimum 700

Among 59 representative types, 10 are tight. The smallest positive slack is 20/3. Positive masses appear in lexical order. The last column gives their contributions to the objective after division by twenty.

       ρ   X   A   B   L·Y   X(L·Y)/20

       0000221   5   4   4   64   16

       0000500   329   0   0   0   0

       0101111   200/3   2   0   18   60

       0110111   360   0   2   14   252

       0401000   220/3   0   12   84   308

       0500000   136   0   0   0   0

       1100111   1980   0   0   0   0

       1111100   20   4   4   64   64

    ΣX = 2970 ,      (ΣXA, ΣXB)/20 = (35/3, 85) .

### Dual multipliers in moment order

       Y0   Y1   Y2   Y3   Y4

       80   -160/3   -140/3   28/3   0

       Y5   Y6   Y7   Y8   Y9

       80/3   40/3   38   34   -4

    b·Y = 14000 ,     9 × (35/3) + 7 × (85) = 700 .

The same supporting line passes through (0, 100) and (35/3, 85). Any rational mixture of the endpoint masses is feasible, with linear cost on the segment.

## Certificate 08   Width 1, model 2

### Weights (2, 1) and minimum 100

Among 59 representative types, 7 are tight. The smallest positive slack is 4/3. Positive masses appear in lexical order. The last column gives their contributions to the objective after division by twenty.

       ρ   X   A   B   L·Y   X(L·Y)/20

       0000500   330   0   0   0   0

       0011111   20   0   0   0   0

       0110111   400   0   2   2   40

       0401000   100   0   12   12   60

       0500000   120   0   0   0   0

       1100111   2000   0   0   0   0

    ΣX = 2970 ,      (ΣXA, ΣXB)/20 = (0, 100) .

### Dual multipliers in moment order

       Y0   Y1   Y2   Y3   Y4

       0   0   4/3   0   0

       Y5   Y6   Y7   Y8   Y9

       0   -8/3   8/3   2/3   0

    b·Y = 2000 ,     2 × (0) + 1 × (100) = 100 .

This solution supplies a vertex of the chain. Reflection gives (100, 0). At the corner the supporting lines meet. Verification keeps both directed cross moments.

## Certificate 09   Width 2, model 0

### Weights (1, 1) and minimum 136

Among 61 representative types, 13 are tight. The smallest positive slack is 4. Positive masses appear in lexical order. The last column gives their contributions to the objective after division by twenty.

       ρ   X   A   B   L·Y   X(L·Y)/20

       0001   276   0   0   0   0

       0011   62   0   0   0   0

       0100   840   0   0   0   0

       0302   20   0   8   8   8

       0320   20   8   0   8   8

       0500   132   0   0   0   0

       1100   1038   0   0   0   0

       1101   564   2   2   4   564/5

       1111   18   4   4   8   36/5

    ΣX = 2970 ,      (ΣXA, ΣXB)/20 = (68, 68) .

### Dual multipliers in moment order

       Y0   Y1   Y2   Y3   Y4

       0   0   0   0   -2

       Y5   Y6   Y7   Y8   —

       0   0   2   2   —

    b·Y = 2720 ,     1 × (68) + 1 × (68) = 136 .

The same supporting line passes through (48, 88) and (88, 48). Any rational mixture of the endpoint masses is feasible, with linear cost on the segment.

## Certificate 10   Width 2, model 0

### Weights (3, 2) and minimum 320

Among 61 representative types, 13 are tight. The smallest positive slack is 10. Positive masses appear in lexical order. The last column gives their contributions to the objective after division by twenty.

       ρ   X   A   B   L·Y   X(L·Y)/20

       0000   58   0   0   0   0

       0001   280   0   0   0   0

       0100   600   0   0   0   0

       0110   240   0   2   4   48

       0302   40   0   8   16   32

       0500   132   0   0   0   0

       1100   1220   0   0   0   0

       1101   320   2   2   10   160

       1111   80   4   4   20   80

    ΣX = 2970 ,      (ΣXA, ΣXB)/20 = (48, 88) .

### Dual multipliers in moment order

       Y0   Y1   Y2   Y3   Y4

       0   0   0   0   -10

       Y5   Y6   Y7   Y8   —

       0   0   6   4   —

    b·Y = 6400 ,     3 × (48) + 2 × (88) = 320 .

The same supporting line passes through (0, 160) and (48, 88). Any rational mixture of the endpoint masses is feasible, with linear cost on the segment.

## Certificate 11   Width 2, model 0

### Weights (2, 1) and minimum 160

Among 61 representative types, 9 are tight. The smallest positive slack is 1. Positive masses appear in lexical order. The last column gives their contributions to the objective after division by twenty.

       ρ   X   A   B   L·Y   X(L·Y)/20

       0000   330   0   0   0   0

       0011   80   0   0   0   0

       0110   720   0   2   2   72

       0302   40   0   8   8   16

       0401   120   0   12   12   72

       0500   60   0   0   0   0

       1100   1620   0   0   0   0

    ΣX = 2970 ,      (ΣXA, ΣXB)/20 = (0, 160) .

### Dual multipliers in moment order

       Y0   Y1   Y2   Y3   Y4

       0   0   0   0   -5

       Y5   Y6   Y7   Y8   —

       0   0   3   2   —

    b·Y = 3200 ,     2 × (0) + 1 × (160) = 160 .

This solution supplies a vertex of the chain. Reflection gives (160, 0). At the corner the supporting lines meet. Verification keeps both directed cross moments.

## Certificate 12   Width 2, model 1

### Weights (1, 1) and minimum 416/3

Among 61 representative types, 11 are tight. The smallest positive slack is 4/3. Positive masses appear in lexical order. The last column gives their contributions to the objective after division by twenty.

       ρ   X   A   B   L·Y   X(L·Y)/20

       0000   346   0   0   0   0

       0101   800/3   2   0   2   80/3

       0110   560   0   2   2   56

       0302   40   0   8   8   16

       0401   40/3   0   12   12   8

       0500   124   0   0   0   0

       1100   1540   0   0   0   0

       1111   80   4   4   8   32

    ΣX = 2970 ,      (ΣXA, ΣXB)/20 = (128/3, 96) .

### Dual multipliers in moment order

       Y0   Y1   Y2   Y3   Y4

       0   4/3   -8/3   -1/3   -13/3

       Y5   Y6   Y7   Y8   —

       -8/3   0   10/3   10/3   —

    b·Y = 8320/3 ,     1 × (128/3) + 1 × (96) = 416/3 .

The same supporting line passes through (128/3, 96) and (96, 128/3). Any rational mixture of the endpoint masses is feasible, with linear cost on the segment.

## Certificate 13   Width 2, model 1

### Weights (3, 2) and minimum 320

Among 61 representative types, 11 are tight. The smallest positive slack is 10. Positive masses appear in lexical order. The last column gives their contributions to the objective after division by twenty.

       ρ   X   A   B   L·Y   X(L·Y)/20

       0000   330   0   0   0   0

       0011   80   0   0   0   0

       0110   720   0   2   4   144

       0302   40   0   8   16   32

       0401   120   0   12   24   144

       0500   60   0   0   0   0

       1100   1620   0   0   0   0

    ΣX = 2970 ,      (ΣXA, ΣXB)/20 = (0, 160) .

### Dual multipliers in moment order

       Y0   Y1   Y2   Y3   Y4

       0   0   0   0   -10

       Y5   Y6   Y7   Y8   —

       0   0   6   4   —

    b·Y = 6400 ,     3 × (0) + 2 × (160) = 320 .

The same supporting line passes through (0, 160) and (128/3, 96). Any rational mixture of the endpoint masses is feasible, with linear cost on the segment.

## Certificate 14   Width 2, model 2

### Weights (1, 1) and minimum 440/3

Among 93 representative types, 12 are tight. The smallest positive slack is 5/6. Positive masses appear in lexical order. The last column gives their contributions to the objective after division by twenty.

       ρ   X   A   B   L·Y   X(L·Y)/20

       0000221   20   4   4   8   8

       0000500   326   0   0   0   0

       0101111   560   2   0   2   56

       0110111   800/3   0   2   2   80/3

       0320000   40   8   0   8   16

       0410000   40/3   12   0   12   8

       0500000   124   0   0   0   0

       1100111   1540   0   0   0   0

       1111100   80   4   4   8   32

    ΣX = 2970 ,      (ΣXA, ΣXB)/20 = (100, 140/3) .

### Dual multipliers in moment order

       Y0   Y1   Y2   Y3   Y4

       10   -5   -25/3   3/4   -41/12

       Y5   Y6   Y7   Y8   Y9

       0   10/3   16/3   16/3   -1/2

    b·Y = 8800/3 ,     1 × (100) + 1 × (140/3) = 440/3 .

The same supporting line passes through (140/3, 100) and (100, 140/3). Any rational mixture of the endpoint masses is feasible, with linear cost on the segment.

## Certificate 15   Width 2, model 2

### Weights (9, 7) and minimum 1120

Among 93 representative types, 12 are tight. The smallest positive slack is 20. Positive masses appear in lexical order. The last column gives their contributions to the objective after division by twenty.

       ρ   X   A   B   L·Y   X(L·Y)/20

       0000221   20   4   4   64   64

       0000500   326   0   0   0   0

       0101111   800/3   2   0   18   240

       0110111   560   0   2   14   392

       0302000   40   0   8   56   112

       0401000   40/3   0   12   84   56

       0500000   124   0   0   0   0

       1100111   1540   0   0   0   0

       1111100   80   4   4   64   256

    ΣX = 2970 ,      (ΣXA, ΣXB)/20 = (140/3, 100) .

### Dual multipliers in moment order

       Y0   Y1   Y2   Y3   Y4

       80   -40   -60   6   -24

       Y5   Y6   Y7   Y8   Y9

       0   40   38   34   -4

    b·Y = 22400 ,     9 × (140/3) + 7 × (100) = 1120 .

The same supporting line passes through (0, 160) and (140/3, 100). Any rational mixture of the endpoint masses is feasible, with linear cost on the segment.

## Certificate 16   Width 2, model 2

### Weights (2, 1) and minimum 160

Among 93 representative types, 7 are tight. The smallest positive slack is 1. Positive masses appear in lexical order. The last column gives their contributions to the objective after division by twenty.

       ρ   X   A   B   L·Y   X(L·Y)/20

       0000500   330   0   0   0   0

       0011111   80   0   0   0   0

       0110111   720   0   2   2   72

       0302000   40   0   8   8   16

       0401000   120   0   12   12   72

       0500000   60   0   0   0   0

       1100111   1620   0   0   0   0

    ΣX = 2970 ,      (ΣXA, ΣXB)/20 = (0, 160) .

### Dual multipliers in moment order

       Y0   Y1   Y2   Y3   Y4

       0   0   0   0   -5

       Y5   Y6   Y7   Y8   Y9

       0   0   3   2   0

    b·Y = 3200 ,     2 × (0) + 1 × (160) = 160 .

This solution supplies a vertex of the chain. Reflection gives (160, 0). At the corner the supporting lines meet. Verification keeps both directed cross moments.

## Certificate 17   Width 3, model 0

### Weights (1, 1) and minimum 168

Among 66 representative types, 13 are tight. The smallest positive slack is 4. Positive masses appear in lexical order. The last column gives their contributions to the objective after division by twenty.

       ρ   X   A   B   L·Y   X(L·Y)/20

       0001   294   0   0   0   0

       0011   180   0   0   0   0

       0100   768   0   0   0   0

       0101   252   2   0   2   126/5

       0302   39   0   8   8   78/5

       0320   81   8   0   8   162/5

       0500   76   0   0   0   0

       1100   806   0   0   0   0

       1101   474   2   2   4   474/5

    ΣX = 2970 ,      (ΣXA, ΣXB)/20 = (105, 63) .

### Dual multipliers in moment order

       Y0   Y1   Y2   Y3   Y4

       0   0   0   0   -2

       Y5   Y6   Y7   Y8   —

       0   0   2   2   —

    b·Y = 3360 ,     1 × (105) + 1 × (63) = 168 .

The same supporting line passes through (24, 144) and (144, 24). Any rational mixture of the endpoint masses is feasible, with linear cost on the segment.

## Certificate 18   Width 3, model 0

### Weights (3, 2) and minimum 360

Among 66 representative types, 13 are tight. The smallest positive slack is 10. Positive masses appear in lexical order. The last column gives their contributions to the objective after division by twenty.

       ρ   X   A   B   L·Y   X(L·Y)/20

       0000   234   0   0   0   0

       0001   60   0   0   0   0

       0011   180   0   0   0   0

       0100   300   0   0   0   0

       0110   720   0   2   4   144

       0302   120   0   8   16   96

       0500   76   0   0   0   0

       1100   1040   0   0   0   0

       1101   240   2   2   10   120

    ΣX = 2970 ,      (ΣXA, ΣXB)/20 = (24, 144) .

### Dual multipliers in moment order

       Y0   Y1   Y2   Y3   Y4

       0   0   0   0   -10

       Y5   Y6   Y7   Y8   —

       0   0   6   4   —

    b·Y = 7200 ,     3 × (24) + 2 × (144) = 360 .

The same supporting line passes through (0, 180) and (24, 144). Any rational mixture of the endpoint masses is feasible, with linear cost on the segment.

## Certificate 19   Width 3, model 0

### Weights (2, 1) and minimum 180

Among 66 representative types, 9 are tight. The smallest positive slack is 1. Positive masses appear in lexical order. The last column gives their contributions to the objective after division by twenty.

       ρ   X   A   B   L·Y   X(L·Y)/20

       0000   330   0   0   0   0

       0011   180   0   0   0   0

       0110   960   0   2   2   96

       0302   120   0   8   8   48

       0401   60   0   12   12   36

       0500   40   0   0   0   0

       1100   1280   0   0   0   0

    ΣX = 2970 ,      (ΣXA, ΣXB)/20 = (0, 180) .

### Dual multipliers in moment order

       Y0   Y1   Y2   Y3   Y4

       0   0   0   0   -5

       Y5   Y6   Y7   Y8   —

       0   0   3   2   —

    b·Y = 3600 ,     2 × (0) + 1 × (180) = 180 .

This solution supplies a vertex of the chain. Reflection gives (180, 0). At the corner the supporting lines meet. Verification keeps both directed cross moments.

## Certificate 20   Width 3, model 1

### Weights (1, 1) and minimum 168

Among 66 representative types, 11 are tight. The smallest positive slack is 4. Positive masses appear in lexical order. The last column gives their contributions to the objective after division by twenty.

       ρ   X   A   B   L·Y   X(L·Y)/20

       0000   354   0   0   0   0

       0011   120   0   0   0   0

       0101   840   2   0   2   84

       0110   120   0   2   2   12

       0111   60   2   2   4   12

       0320   120   8   0   8   48

       0500   76   0   0   0   0

       1100   1220   0   0   0   0

       1101   60   2   2   4   12

    ΣX = 2970 ,      (ΣXA, ΣXB)/20 = (144, 24) .

### Dual multipliers in moment order

       Y0   Y1   Y2   Y3   Y4

       0   0   0   0   -2

       Y5   Y6   Y7   Y8   —

       0   0   2   2   —

    b·Y = 3360 ,     1 × (144) + 1 × (24) = 168 .

The same supporting line passes through (24, 144) and (144, 24). Any rational mixture of the endpoint masses is feasible, with linear cost on the segment.

## Certificate 21   Width 3, model 1

### Weights (3, 2) and minimum 360

Among 66 representative types, 11 are tight. The smallest positive slack is 10. Positive masses appear in lexical order. The last column gives their contributions to the objective after division by twenty.

       ρ   X   A   B   L·Y   X(L·Y)/20

       0000   354   0   0   0   0

       0011   120   0   0   0   0

       0101   120   2   0   6   36

       0110   840   0   2   4   168

       0111   60   2   2   10   30

       0302   120   0   8   16   96

       0500   76   0   0   0   0

       1100   1220   0   0   0   0

       1101   60   2   2   10   30

    ΣX = 2970 ,      (ΣXA, ΣXB)/20 = (24, 144) .

### Dual multipliers in moment order

       Y0   Y1   Y2   Y3   Y4

       0   0   0   0   -10

       Y5   Y6   Y7   Y8   —

       0   0   6   4   —

    b·Y = 7200 ,     3 × (24) + 2 × (144) = 360 .

The same supporting line passes through (0, 180) and (24, 144). Any rational mixture of the endpoint masses is feasible, with linear cost on the segment.

## Certificate 22   Width 3, model 1

### Weights (2, 1) and minimum 180

Among 66 representative types, 7 are tight. The smallest positive slack is 1. Positive masses appear in lexical order. The last column gives their contributions to the objective after division by twenty.

       ρ   X   A   B   L·Y   X(L·Y)/20

       0000   330   0   0   0   0

       0011   180   0   0   0   0

       0110   960   0   2   2   96

       0302   120   0   8   8   48

       0401   60   0   12   12   36

       0500   40   0   0   0   0

       1100   1280   0   0   0   0

    ΣX = 2970 ,      (ΣXA, ΣXB)/20 = (0, 180) .

### Dual multipliers in moment order

       Y0   Y1   Y2   Y3   Y4

       0   0   0   0   -5

       Y5   Y6   Y7   Y8   —

       0   0   3   2   —

    b·Y = 3600 ,     2 × (0) + 1 × (180) = 180 .

This solution supplies a vertex of the chain. Reflection gives (180, 0). At the corner the supporting lines meet. Verification keeps both directed cross moments.

## Certificate 23   Width 3, model 2

### Weights (1, 1) and minimum 345/2

Among 98 representative types, 11 are tight. The smallest positive slack is 5/6. Positive masses appear in lexical order. The last column gives their contributions to the objective after division by twenty.

       ρ   X   A   B   L·Y   X(L·Y)/20

       0000221   45/4   4   4   8   9/2

       0000500   1311/4   0   0   0   0

       0011111   135   0   0   0   0

       0101111   150   2   0   2   15

       0110111   870   0   2   2   87

       0302000   120   0   8   8   48

       0500000   76   0   0   0   0

       1100111   1235   0   0   0   0

       1111100   45   4   4   8   18

    ΣX = 2970 ,      (ΣXA, ΣXB)/20 = (105/4, 585/4) .

### Dual multipliers in moment order

       Y0   Y1   Y2   Y3   Y4

       10   -20/3   -35/6   7/6   -13/6

       Y5   Y6   Y7   Y8   Y9

       10/3   5/3   9/2   9/2   -1/2

    b·Y = 3450 ,     1 × (105/4) + 1 × (585/4) = 345/2 .

The same supporting line passes through (105/4, 585/4) and (585/4, 105/4). Any rational mixture of the endpoint masses is feasible, with linear cost on the segment.

## Certificate 24   Width 3, model 2

### Weights (9, 7) and minimum 1260

Among 98 representative types, 11 are tight. The smallest positive slack is 20/3. Positive masses appear in lexical order. The last column gives their contributions to the objective after division by twenty.

       ρ   X   A   B   L·Y   X(L·Y)/20

       0000500   330   0   0   0   0

       0011111   180   0   0   0   0

       0110111   960   0   2   14   672

       0302000   120   0   8   56   336

       0401000   60   0   12   84   252

       0500000   40   0   0   0   0

       1100111   1280   0   0   0   0

    ΣX = 2970 ,      (ΣXA, ΣXB)/20 = (0, 180) .

### Dual multipliers in moment order

       Y0   Y1   Y2   Y3   Y4

       80   -160/3   -140/3   28/3   -82/3

       Y5   Y6   Y7   Y8   Y9

       80/3   40/3   38   34   -4

    b·Y = 25200 ,     9 × (0) + 7 × (180) = 1260 .

The same supporting line passes through (0, 180) and (105/4, 585/4). Any rational mixture of the endpoint masses is feasible, with linear cost on the segment.

## Certificate 25   Width 4, model 0

### Weights (1, 1) and minimum 176

Among 66 representative types, 13 are tight. The smallest positive slack is 4. Positive masses appear in lexical order. The last column gives their contributions to the objective after division by twenty.

       ρ   X   A   B   L·Y   X(L·Y)/20

       0001   378   0   0   0   0

       0011   320   0   0   0   0

       0100   516   0   0   0   0

       0101   524   2   0   2   262/5

       0302   229/3   0   8   8   458/15

       0320   491/3   8   0   8   982/15

       0500   12   0   0   0   0

       1100   842   0   0   0   0

       1101   138   2   2   4   138/5

    ΣX = 2970 ,      (ΣXA, ΣXB)/20 = (395/3, 133/3) .

### Dual multipliers in moment order

       Y0   Y1   Y2   Y3   Y4

       0   0   0   0   -2

       Y5   Y6   Y7   Y8   —

       0   0   2   2   —

    b·Y = 3520 ,     1 × (395/3) + 1 × (133/3) = 176 .

The same supporting line passes through (64/3, 464/3) and (464/3, 64/3). Any rational mixture of the endpoint masses is feasible, with linear cost on the segment.

## Certificate 26   Width 4, model 0

### Weights (3, 2) and minimum 1120/3

Among 66 representative types, 12 are tight. The smallest positive slack is 10/3. Positive masses appear in lexical order. The last column gives their contributions to the objective after division by twenty.

       ρ   X   A   B   L·Y   X(L·Y)/20

       0000   138   0   0   0   0

       0001   240   0   0   0   0

       0011   320   0   0   0   0

       0100   240   0   0   0   0

       0110   800   0   2   4   160

       0302   560/3   0   8   16   448/3

       0320   160/3   8   0   24   64

       0500   12   0   0   0   0

       1100   980   0   0   0   0

    ΣX = 2970 ,      (ΣXA, ΣXB)/20 = (64/3, 464/3) .

### Dual multipliers in moment order

       Y0   Y1   Y2   Y3   Y4

       0   0   0   0   0

       Y5   Y6   Y7   Y8   —

       0   0   8/3   4   —

    b·Y = 22400/3 ,     3 × (64/3) + 2 × (464/3) = 1120/3 .

The same supporting line passes through (0, 560/3) and (64/3, 464/3). Any rational mixture of the endpoint masses is feasible, with linear cost on the segment.

## Certificate 27   Width 4, model 0

### Weights (2, 1) and minimum 560/3

Among 66 representative types, 10 are tight. The smallest positive slack is 8/3. Positive masses appear in lexical order. The last column gives their contributions to the objective after division by twenty.

       ρ   X   A   B   L·Y   X(L·Y)/20

       0000   330   0   0   0   0

       0011   320   0   0   0   0

       0110   1120   0   2   2   112

       0203   80/3   0   8   8   32/3

       0302   160   0   8   8   64

       0500   100/3   0   0   0   0

       1100   980   0   0   0   0

    ΣX = 2970 ,      (ΣXA, ΣXB)/20 = (0, 560/3) .

### Dual multipliers in moment order

       Y0   Y1   Y2   Y3   Y4

       0   0   0   0   0

       Y5   Y6   Y7   Y8   —

       0   0   4/3   2   —

    b·Y = 11200/3 ,     2 × (0) + 1 × (560/3) = 560/3 .

This solution supplies a vertex of the chain. Reflection gives (560/3, 0). At the corner the supporting lines meet. Verification keeps both directed cross moments.

## Certificate 28   Width 4, model 1

### Weights (1, 1) and minimum 560/3

Among 66 representative types, 11 are tight. The smallest positive slack is 8/9. Positive masses appear in lexical order. The last column gives their contributions to the objective after division by twenty.

       ρ   X   A   B   L·Y   X(L·Y)/20

       0000   330   0   0   0   0

       0005   16/3   0   0   0   0

       0011   320   0   0   0   0

       0101   1120   2   0   2   112

       0320   560/3   8   0   8   224/3

       0500   28   0   0   0   0

       1100   980   0   0   0   0

    ΣX = 2970 ,      (ΣXA, ΣXB)/20 = (560/3, 0) .

### Dual multipliers in moment order

       Y0   Y1   Y2   Y3   Y4

       0   0   8/9   0   -2/9

       Y5   Y6   Y7   Y8   —

       0   -16/9   10/9   10/9   —

    b·Y = 11200/3 ,     1 × (560/3) + 1 × (0) = 560/3 .

The same supporting line passes through (0, 560/3) and (560/3, 0). Any rational mixture of the endpoint masses is feasible, with linear cost on the segment.

## Certificate 29   Width 4, model 2

### Weights (1, 1) and minimum 560/3

Among 98 representative types, 11 are tight. The smallest positive slack is 80/63. Positive masses appear in lexical order. The last column gives their contributions to the objective after division by twenty.

       ρ   X   A   B   L·Y   X(L·Y)/20

       0000500   330   0   0   0   0

       0005000   16/3   0   0   0   0

       0011111   320   0   0   0   0

       0110111   1120   0   2   2   112

       0302000   560/3   0   8   8   224/3

       0500000   28   0   0   0   0

       1100111   980   0   0   0   0

    ΣX = 2970 ,      (ΣXA, ΣXB)/20 = (0, 560/3) .

### Dual multipliers in moment order

       Y0   Y1   Y2   Y3   Y4

       80/63   0   -40/63   -4/63   2/21

       Y5   Y6   Y7   Y8   Y9

       -80/63   0   86/63   86/63   -4/63

    b·Y = 11200/3 ,     1 × (0) + 1 × (560/3) = 560/3 .

The same supporting line passes through (0, 560/3) and (560/3, 0). Any rational mixture of the endpoint masses is feasible, with linear cost on the segment.

## Certificate 30   Width 5, model 0

### Weights (1, 1) and minimum 190

Among 66 representative types, 14 are tight. The smallest positive slack is 5. Positive masses appear in lexical order. The last column gives their contributions to the objective after division by twenty.

       ρ   X   A   B   L·Y   X(L·Y)/20

       0001   375   0   0   0   0

       0011   500   0   0   0   0

       0100   525   0   0   0   0

       0101   600   2   0   2   60

       0203   75   0   8   8   30

       0320   175   8   0   8   70

       1100   570   0   0   0   0

       1101   150   2   2   4   30

    ΣX = 2970 ,      (ΣXA, ΣXB)/20 = (145, 45) .

### Dual multipliers in moment order

       Y0   Y1   Y2   Y3   Y4

       0   0   0   -1/2   -1/2

       Y5   Y6   Y7   Y8   —

       0   0   2   2   —

    b·Y = 3800 ,     1 × (145) + 1 × (45) = 190 .

The same supporting line passes through (20, 170) and (170, 20). Any rational mixture of the endpoint masses is feasible, with linear cost on the segment.

## Certificate 31   Width 5, model 0

### Weights (3, 2) and minimum 400

Among 66 representative types, 12 are tight. The smallest positive slack is 10/3. Positive masses appear in lexical order. The last column gives their contributions to the objective after division by twenty.

       ρ   X   A   B   L·Y   X(L·Y)/20

       0000   150   0   0   0   0

       0001   225   0   0   0   0

       0011   500   0   0   0   0

       0100   225   0   0   0   0

       0110   900   0   2   4   180

       0203   75   0   8   16   60

       0302   125   0   8   16   100

       0320   50   8   0   24   60

       1100   720   0   0   0   0

    ΣX = 2970 ,      (ΣXA, ΣXB)/20 = (20, 170) .

### Dual multipliers in moment order

       Y0   Y1   Y2   Y3   Y4

       0   0   0   0   0

       Y5   Y6   Y7   Y8   —

       0   0   8/3   4   —

    b·Y = 8000 ,     3 × (20) + 2 × (170) = 400 .

The same supporting line passes through (0, 200) and (20, 170). Any rational mixture of the endpoint masses is feasible, with linear cost on the segment.

## Certificate 32   Width 5, model 0

### Weights (2, 1) and minimum 200

Among 66 representative types, 10 are tight. The smallest positive slack is 8/3. Positive masses appear in lexical order. The last column gives their contributions to the objective after division by twenty.

       ρ   X   A   B   L·Y   X(L·Y)/20

       0000   330   0   0   0   0

       0011   500   0   0   0   0

       0110   1200   0   2   2   120

       0203   100   0   8   8   40

       0302   100   0   8   8   40

       0500   20   0   0   0   0

       1100   720   0   0   0   0

    ΣX = 2970 ,      (ΣXA, ΣXB)/20 = (0, 200) .

### Dual multipliers in moment order

       Y0   Y1   Y2   Y3   Y4

       0   0   0   0   0

       Y5   Y6   Y7   Y8   —

       0   0   4/3   2   —

    b·Y = 4000 ,     2 × (0) + 1 × (200) = 200 .

This solution supplies a vertex of the chain. Reflection gives (200, 0). At the corner the supporting lines meet. Verification keeps both directed cross moments.

## Certificate 33   Width 5, model 1

### Weights (1, 1) and minimum 200

Among 66 representative types, 11 are tight. The smallest positive slack is 8/9. Positive masses appear in lexical order. The last column gives their contributions to the objective after division by twenty.

       ρ   X   A   B   L·Y   X(L·Y)/20

       0000   330   0   0   0   0

       0005   20   0   0   0   0

       0011   500   0   0   0   0

       0101   1200   2   0   2   120

       0320   200   8   0   8   80

       1100   720   0   0   0   0

    ΣX = 2970 ,      (ΣXA, ΣXB)/20 = (200, 0) .

### Dual multipliers in moment order

       Y0   Y1   Y2   Y3   Y4

       0   0   8/9   0   -2/9

       Y5   Y6   Y7   Y8   —

       0   -16/9   10/9   10/9   —

    b·Y = 4000 ,     1 × (200) + 1 × (0) = 200 .

The same supporting line passes through (0, 200) and (200, 0). Any rational mixture of the endpoint masses is feasible, with linear cost on the segment.

## Certificate 34   Width 5, model 2

### Weights (1, 1) and minimum 200

Among 98 representative types, 11 are tight. The smallest positive slack is 80/63. Positive masses appear in lexical order. The last column gives their contributions to the objective after division by twenty.

       ρ   X   A   B   L·Y   X(L·Y)/20

       0000500   330   0   0   0   0

       0005000   20   0   0   0   0

       0011111   500   0   0   0   0

       0110111   1200   0   2   2   120

       0302000   200   0   8   8   80

       1100111   720   0   0   0   0

    ΣX = 2970 ,      (ΣXA, ΣXB)/20 = (0, 200) .

### Dual multipliers in moment order

       Y0   Y1   Y2   Y3   Y4

       80/63   0   -40/63   -4/63   2/21

       Y5   Y6   Y7   Y8   Y9

       -80/63   0   86/63   86/63   -4/63

    b·Y = 4000 ,     1 × (0) + 1 × (200) = 200 .

The same supporting line passes through (0, 200) and (200, 0). Any rational mixture of the endpoint masses is feasible, with linear cost on the segment.
