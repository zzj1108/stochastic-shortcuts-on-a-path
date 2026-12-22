# 604　Joint deficits without a saturated reference

Zijia Zhang　·　2026-12-23　·　Working paper, not peer reviewed. Directed by the author with research, proof and writing assistance from ChatGPT.

### Uniqueness at the same pentagon

Consider a fixed pentagon of a hypothetical Moore graph of degree 57 and diameter two. Partition each of the five external neighbourhoods into five colours of eleven points each. Adjacent rim points must have the same colour. Let M and M′ count the monochromatic far vertices under two such colourings.

> **If M plus M′ is at least 1061, a unique permutation matches the two colourings. Their monochromatic sets coincide and their counts agree. Neither colouring needs to be known to attain saturation.**

We count ordered repetitions of each old colour, then add new repetitions inside the old monochromatic blocks. These terms have disjoint supports. This allocation keeps track of mixed rows under both colourings while controlling the total.

    M ≥ 531 ,   M′ ≥ 531     ⇒     M = M′ .

This comparison neither constructs a colouring of count 531 nor upgrades that count alone to 550.

## 01   Why the previous comparison stops

A colouring reaching 536 is restored to 550 by study 593. Every remaining far vertex then sees all five colours once and its five positions can be indexed by old colours. The restrictions of studies 602 and 603 on a second colouring use precisely these positions.

With counts of 533 and 532 that starting point is unavailable. An old mixed row can contain an old colour twice while omitting another. Treating it as a rainbow row would produce an incorrect intersection count.

Here each old colour is allowed multiplicity anywhere from zero to five at a far vertex. For one old colour we count how often the second colouring separates its occurrences. Geometry still gives that quantity exactly.

For example 533 and 532 together exceed the threshold, forcing equality and thus excluding coexistence at one pentagon. Two counts of 532 instead imply equivalence.

## 02   Two-step walks and cells

The graph has 3250 vertices. Its adjacency matrix A satisfies the identity that A squared plus A is 56 times the identity plus the all-ones matrix. Write C, R and F for the pentagon, rim and far region. Use the same letters for their indicators.

    AC = 2C + R ,        AR = 50C − 3R + 5 .

Call U stable along the rim if it consists of entire rim components. Let h be AU restricted to the pentagon. The two-step identity implies that three times h at each point plus the values at its two pentagon neighbours equals |U|.

Subtract the constant solution. A positive maximum absolute deviation would require three times the maximum to be at most twice itself. Hence every pentagon vertex has exactly |U|/5 neighbours in U. Call this integer the width.

The cells Uᵢⱼ are intersections of old rim classes Wᵢ and new rim classes W′ⱼ. They are stable and their widths aᵢⱼ form a nonnegative five-by-five integer matrix with line sums eleven.

## 03   Moments without saturation

Given a stable set U of width m, define p as AU on F and zero elsewhere. Stability gives a decomposition across the three regions. Summing over the graph and applying the two-step identity to the quadratic form yields

    AU = mC + 2U + p ,       Σ p = 270m ,

    Σ p(p−1) = 20m(m−1) .

Indeed the square norm of AU is 56|U| plus |U| squared minus the inner product of U with AU. The latter is 2|U|. Subtract the square contributions of the core and the rim, then subtract the far first moment to obtain the factorial identity.

These equations apply to the entire old class, an individual cell and its complement within the class. Three applications suffice for the product formula controlling the cost of a split.

## 04   Units of deficit

Let Pᵢ denote the far vertices seeing five instances of old colour i. Write Q for the far vertices that are not monochromatic. Define P′ⱼ and Q′ similarly. Let δᵢ equal 110 minus the size of Pᵢ and let D be the total deficit.

    D = Σ δᵢ = 550−M ,       D′ = 550−M′ .

Applying the factorial formula to a full old class gives 2200. Each monochromatic point of that colour contributes twenty. All remaining contributions come from Q. Writing rᵢ for the old multiplicity at a far point gives

    Σ(x ∈ Q) rᵢ(x)(rᵢ(x)−1) = 20δᵢ .

Thus D and D′ are nonnegative and twenty times each deficit counts all ordered repeated-colour pairs on its mixed region. Local inequalities will use ordered pairs throughout. Division by twenty is postponed until the final conversion.

## 05   One row of the width matrix

Fix an old colour i and abbreviate aᵢⱼ to aⱼ. At a far vertex x let r be the number of neighbours in the old class and uⱼ the number also having new colour j. The five entries of u sum to r. Set all these counts to zero outside the far region.

    bⱼ = aⱼ(11−aⱼ) ,        s = Σ bⱼ .

Define vⱼ as uⱼ times the difference r minus uⱼ. It chooses the first old-i position of new colour j and a second of another new colour. Subtract the factorial moments of the cell and its complement from that of the entire old class. The remainder is twice the sum of vⱼ.

    Σₓ vⱼ(x) = 20bⱼ .

The identity requires no rainbow condition on old mixed vertices and no restriction on which colours occur at new mixed vertices. Stable cells and the row sum suffice.

## 06   Separation and retention

Let c count ordered pairs of old colour i separated by the new colouring. Each unordered pair of distinct new colours occurs in both orientations. Thus twice any vⱼ is at most c and the total of c is determined by the width profile.

    c = r(r−1) − Σ uⱼ(uⱼ−1) ,        Σₓ c(x) = 20s .

Two positions can also share both their old and their new colour. A far vertex in both monochromatic blocks i and j retains all twenty ordered pairs. Remove this case of total retention and denote the remaining repetitions by wⱼ.

    wⱼ = uⱼ(uⱼ−1) − 20 [x ∈ Pᵢ ∩ P′ⱼ] ,       e = Σ wⱼ .

The cell factorial moment gives a total of 20εⱼ for the nonnegative wⱼ. Write d for the sum of the five ε values. This row quantity differs from the whole-colouring deficit D.

    εⱼ = aⱼ(aⱼ−1) − |Pᵢ ∩ P′ⱼ| .

## 07   Allocating the two deficits

Assign a cost lᵢ to colour i at vertex x. On an old mixed row take the ordered repetitions of old colour i. On a row of old block i that becomes mixed, take the total repetitions of all new colours. Assign zero in the remaining cases.

    lᵢ = [x ∈ Q] r(r−1) + [x ∈ Pᵢ ∩ Q′] Σⱼ uⱼ(uⱼ−1) .

The second term works because on Pᵢ all five positions have old colour i. Thus u is the full new multiplicity vector. Rows mixed on both sides use only the first term, avoiding repeated use of new repetitions by several old colours.

Let Lᵢ be the sum over the graph. Summing the first term over all old colours gives exactly twenty times D. In the second term the old blocks are disjoint, so its total is at most twenty times D′.

    Σᵢ Lᵢ ≤ 20(D + D′) .

## 08   Three pointwise states

Suppress i. Distinguish three cases for the r positions belonging to this old colour. When r is at most four, every wⱼ is the original factorial product and l equals r(r−1). This also covers r equal to zero on a different old monochromatic block.

    0 ≤ r ≤ 4     ⇒     c + e = l = r(r−1) .

When r equals five and the new row is mixed, separation plus retention is twenty and l equals e. When both rows are constant with r equal to five, total retention has been subtracted and all three quantities vanish.

    r = 5 , x ∈ Q′      ⇒     c + e = 20 ,  l = e ,

    r = 5 , x ∉ Q′      ⇒     c = e = l = 0 .

In every state wⱼ lies between zero and e, and e is at most l. Summing gives L at least 20d. The next three estimates also use separation c when d is small.

## 09   The first local inequality

Fix a new colour j and abbreviate vⱼ to v. The following inequality holds at every vertex. The separation term c absorbs part of the product and l covers the excess.

    10v ≤ 3c + 3l .

For r at most four we have twice v at most c, and c at most l. Thus the right side is at least six times c and hence at least twelve times v. When both rows are constant and r equals five, v vanishes. Only an old constant row becoming mixed remains.

Here c plus l is twenty and v is uⱼ times five minus uⱼ. This product reaches at most six for integers from zero to five. Equality in this case requires uⱼ to equal two or three.

Sum over the graph and apply sections 5 and 6 to get

    200bⱼ ≤ 60s + 3L .

This suffices for many profiles. A nearly intact class requires a different coefficient.

## 10   Improving the width-one case

A width-one cell contains five rim points forming a pentagon. Any two are at distance at most two. A far vertex can therefore see at most one of them, so uⱼ is at most one.

    10v ≤ 2c + 3l .

For r at most four the right hand side is at least five times c and hence at least ten times v. For r equal to five on a new mixed row, v is at most four. The right side is then forty plus l, sufficient for the claim. The doubly constant case is immediate.

If the row contains a ten, its other entries are one and three zeros. For that width-one cell bⱼ equals ten while s equals twenty. Consequently

    2000 ≤ 40s + 3L ,       L ≥ 400 .

There are just two positive cells. Twice this bound of four hundred supplies the uniform constant eight hundred used below.

## 11   Retaining the other cells' repetitions

For a width-four cell the first estimate can be too weak. Keep the repetitions outside the chosen cell explicitly. Set w equal to wⱼ. The added term below is always nonnegative.

    5v − c + 5(e−w) ≤ 6l .

For r at most four use twice v at most c and e plus c equal to l. The left hand side is at most three halves of c plus five times e, hence at most six times l. On a doubly constant row every term vanishes.

For r equal to five on a newly mixed row, substitute twenty minus e for c and e for l. Rearrangement leaves the inequality below. The difference between the sides is ten times (u−1)(u−2), nonnegative for integral u.

    5u(5−u) − 5u(u−1) ≤ 20 .

Summing over the vertices yields the strengthened estimate, including the other cells' residual repetitions.

    100bⱼ − 20s + 100(d−εⱼ) ≤ 6L .

## 12   Geometric input for small cells

A width-two cell supplies at most three neighbours. No row can take all five positions there. Its ε is therefore exactly two. At width three, five selected vertices must cover the fifteen points by disjoint closed rim neighbourhoods.

If two exterior vertices attain this capacity and share a selection, the point three steps along that cycle must also be shared. This would give two common neighbours. At most three rows fill the cell and ε is at least three.

    aⱼ ∈ {2,3}    ⇒    εⱼ ≥ aⱼ .

The local packing proof from study 603 did not require saturation. Here the application to cells is re-established under two general sets of local hypotheses, so the conclusion no longer inherits a saturated reference.

In particular, for widths at most three, twice ε is at least three times the width minus three times the indicator of a positive entry.

## 13   Largest cell and support size

Write n for the number of positive cells in the row and m for its largest width. A split row has no eleven, so n ranges from two through five and m from three through ten. The line sum implies nm at least eleven.

To limit reliance on enumeration use three upper bounds on s. The first follows from nonnegativity of (x−2)(x−3) and the second from (x−3)(x−4). For a zero cell use zero directly.

    s ≤ 66 + 6n ,       s ≤ 44 + 12n .

For the third write each summand as ten times x minus x(x−1), retaining just the subtraction from the largest cell.

    s ≤ 110 − m(m−1) .

At m equal to four, use x(11−x) at most eight times x plus two. For one specified four this upper bound exceeds its true term by six. Subtract the six to obtain s at most 92.

## 14   A uniform row bound

> **Every split row satisfies nL at least 800, where n is its support size and L is the total allocated cost in ordered pairs.**

First let the maximum m be three. Since nm is at least eleven, n can be only four or five. Section 12 gives twice d at least 33 minus 3n. Hence L is at least ten times that difference. The product bounds are 840 and 900 respectively.

For m equal to four and n equal to three use s at most eighty and the first estimate in section 9. At the largest cell b equals twenty-eight, giving three times L at least 800. For n equal to five use s at most 92 and the stronger bound in section 11 to give six times L at least 960.

If m and n both equal four, positive cells cannot all be ones and fours because their sum would be congruent to four modulo three. Thus outside the maximum there is a two or three, giving d minus ε at least two.

    6L ≥ 2800 − 20·90 + 200 = 1200 .

## 15   Finishing the arithmetic

For maximum width between five and nine, take the least U of the first three upper bounds in section 13. Apply section 9 to a largest cell. The table lists lower bounds for three times nL, without rounding up. A dash indicates nm below eleven.

    3nL ≥ n(200m(11−m) − 60U) .

       m / n   2   3   4   5

       5   –   3600   2400   3000

       6   3840   3600   4800   6000

       7   3040   4560   6080   7600

       8   3120   4680   6240   7800

       9   2640   3960   5280   6600

Some displayed parameter combinations need not be realizable by a partition. The relaxed inequalities still apply. Every displayed entry is at least 2400. Division by three gives the desired bound. Section 10 covers maximum width ten.

All arithmetic is integral. The Lean numerical lemma keeps the ranges for the largest entry and support and uses the inequalities just proved to exclude any combination violating the result.

## 16   Passing from rows to the matrix

Let h be the number of split rows. An intact row contains eleven in a single cell and consumes its entire column. Different intact rows use different columns. Deleting them leaves h rows and h columns. No split row can have support greater than h.

On each split row nL is at least 800. Since L is nonnegative we may replace n by h. Sum over the split rows and include the nonnegative costs of intact rows on the right.

    800 h ≤ h Σᵢ Lᵢ ≤ 20h(D+D′) .

For positive h, cancellation gives joint deficit at least forty. We cancel only in the presence of a genuine split. With h zero every old class matches a new one and no positive lower bound on the deficit of equivalent colourings is needed.

Treating every row as having five positive cells would weaken the bound. Changes involving only two old colours need the strongest per-row estimates.

## 17   Uniqueness without restoration

If the two counts sum to at least 1061, the joint deficit is at most thirty-nine. This contradicts the existence of a split row. Every row therefore has an entry eleven and each column has exactly one as well.

For row i and its matched column j the intersection has 55 points, the full size of either class. Therefore Wᵢ equals W′ⱼ. Distinct nonempty colour classes cannot be equal, so the target j is unique for each i.

Membership of a far vertex in block i is equivalent to having five neighbours in Wᵢ. The far regions agree and the same permutation matches the monochromatic blocks. The mixed regions agree as well.

    M + M′ ≥ 1061   ⇒   B = B′ ,    Q = Q′ ,    M = M′ .

In particular the sum 1061 itself is impossible. This parity conclusion comes from forced equality. No parity assumption on either count was used.

## 18   Consequences for a search

Consider equivalence classes modulo colour names for a fixed graph and pentagon. If one admissible colouring has count m, every different class has count at most 1060 minus m. The table includes the stronger bound of study 603 when its hypotheses hold.

       m   1060−m   best here

       525   535   535

       530   530   530

       531   529   529

       533   527   527

       535   525   525

       550   510   450

There is at most one class reaching 531. If its count is 535, a second colouring reaching 526 must be in that same class. Its actual count is then forced to be 535 too.

Counts 536 through 549 are omitted because study 593 already excludes them. Each row gives a conditional bound without asserting existence of its first entry.

## 19   How much is lost locally?

The inequalities so far are uniform. To measure slack, construct a finite linear program for each unordered split profile. It uses only five-dimensional multiplicity vectors from a single old class. This isolates the row argument while leaving simultaneous realization across classes open.

Fix widths v. A type u has nonnegative integer coordinates summing from two to five. Its entries obey the packing cap for each cell and the absolute limit five. Types of total zero or one make no contribution to second moments or cost and are initially omitted.

    0 ≤ uⱼ ≤ min(5, floor(5vⱼ/3)) .

The variable Xᵤ records how often that type occurs in the old projection. Allow nonnegative real values and minimize weighted cost. The optimum is a lower bound for any actual integer cost.

Charge r(r−1) below five, zero for a constant five and the sum of coordinate factorial products for every other five. This is exactly section 7's allocation.

## 20   Equality constraints

For each pair with j at most k define Tⱼₖ(u) as the product uⱼuₖ when the indices differ and as uⱼ(uⱼ−1) on the diagonal. Geometry fixes every second moment within a row.

    Σᵤ Xᵤ Tⱼₖ(u) = 20 Tⱼₖ(v) .

For different indices, apply the factorial identity to the union of two cells and subtract the individual factorial moments. A zero right side corresponds to identically zero coefficients by packing. For instance at width one the multiplicity can only be zero or one. Delete these redundant rows.

The basic program keeps these equalities alone. A strengthened program adds upper bounds on first moments, since discarded singletons have nonnegative first moments. Cells of width three also receive the retention cap of three.

    Σᵤ Xᵤ uⱼ ≤ 270vⱼ ,       X(5eⱼ) ≤ 3    if vⱼ = 3 .

Restoring singletons requires 2970 total occurrences, exactly the number of far vertices. Each nonempty row uses an occurrence, so empty rows can fill the remaining slots.

## 21   Certificates for both bounds

Write T for the constraint matrix, b for the right side and l for the type costs. Multipliers on equalities may have either sign. Multipliers on the additional upper bounds must be nonpositive. Combine them into a vector y.

    Tᵀ y ≤ l ,       yᵀ b ≤ yᵀ T X ≤ lᵀ X .

A feasible nonnegative X gives an upper bound and a feasible y gives a lower bound. Equality as rational numbers certifies the exact optimum, independently of the status returned by the floating-point search.

The archive stores basic certificates in duals.json and strengthened certificates in plus.json. The checker reconstructs the coefficient arrays for every certificate, verifies each dual inequality and each primal constraint, then compares objectives.

The search script requires SciPy and is used only to generate candidates. Checking the supplied certificates requires only the Python standard library. Neither computation replaces the graph argument.

## 22   The smallest two-cell certificate

Omit zero cells and take v equal to one and ten. The two nontrivial equalities require cross product total 200 and factorial sum 1800 inside the larger cell. The following is a feasible solution.

       u   X   T₀₁   T₁₁   l   lX

       0 5   90   0   20   0   0

       1 1   200   1   0   2   400

Use multiplier two on the cross equation and zero elsewhere. Below total five, twice the cross product is at most the number of all ordered pairs. At total five, the width-one cap permits only one plus four in a nonconstant row. Twice the product is eight and cost is twelve.

Both bounds equal 400. In this local optimum no old constant row becomes mixed. Every cost is carried by rows mixed from the start. Requiring compatibility with the reverse calculation creates further constraints beyond this program.

## 23   What changes with three cells

Take widths three, four and four. Give each cross equation multiplier one half and every diagonal equation zero. When five positions are distributed among three cells, the smallest nonconstant repetition cost is four, attained by two, two and one.

Below five, the cross products sum to at most half the ordered pair count. At total five, their sum equals half of twenty minus the repetition cost. Multiplying by one half gives at most the cost precisely when the cost is at least four. Constant rows have both sides zero.

    L ≥ (20/2)(3·4 + 3·4 + 4·4) = 400 .

For the upper bound take the three constants with weights two, four and four, and types 122, 212 and 221 with weights sixty, twenty and twenty. Their factorial sums are 120, 240 and 240, just as required.

## 24   Where the strengthened program matters

Of the 36 split profiles, only two, two, two, two and three has a larger optimum after adding the first-moment and width-three caps. Its basic optimum is 640 over three, rising to 220.

    L₀ = 640/3 ,       L₁ = 220 .

There is a solver-independent explanation. Each width-two cell contributes two units of ε. The width-three cell retains at most three rows and hence contributes at least three units. Section 8 gives L at least twenty times eleven. The strengthened certificate attains that number.

The basic program permits weight ten thirds on the constant type of the width-three cell. That fractional value does not determine which costs are attained by integer solutions. The strengthened program incorporates the geometric restriction explicitly.

## 25   Bounds by number of active classes

For each support n take the least certified optimum of the strengthened program. With only h old classes splitting, the support of each such row is at most h. Its cost is therefore at least the minimum up through h.

       h   min L   h min L / 20   D+D′ ≥

       2   400   40   40

       3   400   60   60

       4   250   50   50

       5   1440/7   360/7   52

The last column uses integrality of both deficits. The cheapest individual row need not tile a matrix with the prescribed column sums. The table gives lower bounds without asserting attainable joint minima.

In particular, inequivalent colourings with joint deficit below fifty can survive these tests only with two split rows. A further improvement should use the simultaneous conditions at each far vertex when the roles of the two colourings are reversed.

## 26   Verification and certificate notation

Free604 derives cell counts under general local assumptions. Price604 verifies the cost and the three local inequalities. Row604 proves the nL bound and the capacity argument. The theorem unanchored in P604 uses the two local hypotheses, equal core sets and the combined threshold.

> **The main uniqueness theorem is independent of the linear programs. Sections 19–25 and the appendix use written arguments and rational certificates. Each X projects one old class and does not specify a graph.**

In each five-digit tuple the digits count new colours zero through four inside the old colour. X is the type weight, l is its cost and the final column is their product. Dual coordinates follow lexicographic order of pairs with j at most k, omitting zero right sides.

Run sh replay.sh with Lean 4.19.0 and python check.py with the standard library in the extracted archive. All graph statements retain the existence assumption.

## Certificate 01   Widths 0,0,0,1,10

### Basic value 400 and strengthened value 400

This profile has 2 positive cells, 8 types and 2 nontrivial moments. Here is a primal solution of the strengthened problem with zero weights omitted.

       u   r   X   l   lX

       00005   5   90   0   0

       00011   2   200   2   400

    34=2

Only nonzero multipliers are listed. A pair jk denotes a moment, T a retention cap and F a first-moment cap. All 2 used types are among the 2 tight dual columns.

    bᵀy = 400 + (0) = 400 ,      nL ≥ 800 .

## Certificate 02   Widths 0,0,0,2,9

### Basic value 640 and strengthened value 640

This profile has 2 positive cells, 15 types and 3 nontrivial moments. Here is a primal solution of the strengthened problem with zero weights omitted.

       u   r   X   l   lX

       00005   5   66   0   0

       00011   2   240   2   480

       00023   5   20   8   160

    33=-2    34=2

Only nonzero multipliers are listed. A pair jk denotes a moment, T a retention cap and F a first-moment cap. All 3 used types are among the 3 tight dual columns.

    bᵀy = 640 + (0) = 640 ,      nL ≥ 1280 .

## Certificate 03   Widths 0,0,0,3,8

### Basic value 720 and strengthened value 720

This profile has 2 positive cells, 18 types and 3 nontrivial moments. Here is a primal solution of the strengthened problem with zero weights omitted.

       u   r   X   l   lX

       00005   5   38   0   0

       00011   2   120   2   240

       00023   5   60   8   480

    33=-2    34=2

Only nonzero multipliers are listed. A pair jk denotes a moment, T a retention cap and F a first-moment cap. All 3 used types are among the 3 tight dual columns.

    bᵀy = 720 + (0) = 720 ,      nL ≥ 1440 .

## Certificate 04   Widths 0,0,0,4,7

### Basic value 2240/3 and strengthened value 2240/3

This profile has 2 positive cells, 18 types and 3 nontrivial moments. Here is a primal solution of the strengthened problem with zero weights omitted.

       u   r   X   l   lX

       00005   5   14   0   0

       00023   5   280/3   8   2240/3

       00050   5   8/3   0   0

    34=4/3

Only nonzero multipliers are listed. A pair jk denotes a moment, T a retention cap and F a first-moment cap. All 3 used types are among the 4 tight dual columns.

    bᵀy = 2240/3 + (0) = 2240/3 ,      nL ≥ 4480/3 .

## Certificate 05   Widths 0,0,0,5,6

### Basic value 800 and strengthened value 800

This profile has 2 positive cells, 18 types and 3 nontrivial moments. Here is a primal solution of the strengthened problem with zero weights omitted.

       u   r   X   l   lX

       00023   5   100   8   800

       00050   5   10   0   0

    34=4/3

Only nonzero multipliers are listed. A pair jk denotes a moment, T a retention cap and F a first-moment cap. All 2 used types are among the 4 tight dual columns.

    bᵀy = 800 + (0) = 800 ,      nL ≥ 1600 .

## Certificate 06   Widths 0,0,1,1,9

### Basic value 600 and strengthened value 600

This profile has 3 positive cells, 16 types and 4 nontrivial moments. Here is a primal solution of the strengthened problem with zero weights omitted.

       u   r   X   l   lX

       00005   5   66   0   0

       00011   2   120   2   240

       00101   2   120   2   240

       00113   5   20   6   120

    23=-6    24=2    34=2

Only nonzero multipliers are listed. A pair jk denotes a moment, T a retention cap and F a first-moment cap. All 4 used types are among the 4 tight dual columns.

    bᵀy = 600 + (0) = 600 ,      nL ≥ 1800 .

## Certificate 07   Widths 0,0,1,2,8

### Basic value 640 and strengthened value 640

This profile has 3 positive cells, 28 types and 5 nontrivial moments. Here is a primal solution of the strengthened problem with zero weights omitted.

       u   r   X   l   lX

       00005   5   38   0   0

       00011   2   80   2   160

       00023   5   20   8   160

       00101   2   40   2   80

       00113   5   40   6   240

    23=-6    24=2    33=-2    34=2

Only nonzero multipliers are listed. A pair jk denotes a moment, T a retention cap and F a first-moment cap. All 5 used types are among the 5 tight dual columns.

    bᵀy = 640 + (0) = 640 ,      nL ≥ 1920 .

## Certificate 08   Widths 0,0,1,3,7

### Basic value 1880/3 and strengthened value 1880/3

This profile has 3 positive cells, 32 types and 5 nontrivial moments. Here is a primal solution of the strengthened problem with zero weights omitted.

       u   r   X   l   lX

       00005   5   50/3   0   0

       00023   5   40   8   320

       00032   5   10/3   8   80/3

       00113   5   40   6   240

       00122   5   10   4   40

    23=-2    24=4/3    34=4/3

Only nonzero multipliers are listed. A pair jk denotes a moment, T a retention cap and F a first-moment cap. All 5 used types are among the 6 tight dual columns.

    bᵀy = 1880/3 + (0) = 1880/3 ,      nL ≥ 1880 .

## Certificate 09   Widths 0,0,1,4,6

### Basic value 640 and strengthened value 640

This profile has 3 positive cells, 32 types and 5 nontrivial moments. Here is a primal solution of the strengthened problem with zero weights omitted.

       u   r   X   l   lX

       00005   5   10   0   0

       00023   5   30   8   240

       00032   5   20   8   160

       00113   5   20   6   120

       00122   5   30   4   120

    23=-2    24=4/3    34=4/3

Only nonzero multipliers are listed. A pair jk denotes a moment, T a retention cap and F a first-moment cap. All 5 used types are among the 6 tight dual columns.

    bᵀy = 640 + (0) = 640 ,      nL ≥ 1920 .

## Certificate 10   Widths 0,0,1,5,5

### Basic value 600 and strengthened value 600

This profile has 3 positive cells, 32 types and 5 nontrivial moments. Here is a primal solution of the strengthened problem with zero weights omitted.

       u   r   X   l   lX

       00005   5   10   0   0

       00032   5   50   8   400

       00122   5   50   4   200

    23=-2/3    34=4/3

Only nonzero multipliers are listed. A pair jk denotes a moment, T a retention cap and F a first-moment cap. All 3 used types are among the 5 tight dual columns.

    bᵀy = 600 + (0) = 600 ,      nL ≥ 1800 .

## Certificate 11   Widths 0,0,2,2,7

### Basic value 1760/3 and strengthened value 1760/3

This profile has 3 positive cells, 44 types and 6 nontrivial moments. Here is a primal solution of the strengthened problem with zero weights omitted.

       u   r   X   l   lX

       00005   5   50/3   0   0

       00032   5   20/3   8   160/3

       00113   5   80   6   480

       00302   5   20/3   8   160/3

    23=-2    24=4/3    34=4/3

Only nonzero multipliers are listed. A pair jk denotes a moment, T a retention cap and F a first-moment cap. All 4 used types are among the 8 tight dual columns.

    bᵀy = 1760/3 + (0) = 1760/3 ,      nL ≥ 1760 .

## Certificate 12   Widths 0,0,2,3,6

### Basic value 560 and strengthened value 560

This profile has 3 positive cells, 48 types and 6 nontrivial moments. Here is a primal solution of the strengthened problem with zero weights omitted.

       u   r   X   l   lX

       00005   5   28/3   0   0

       00023   5   40/3   8   320/3

       00050   5   2/3   0   0

       00113   5   40   6   240

       00122   5   40   4   160

       00302   5   20/3   8   160/3

    23=-2    24=4/3    34=4/3

Only nonzero multipliers are listed. A pair jk denotes a moment, T a retention cap and F a first-moment cap. All 6 used types are among the 9 tight dual columns.

    bᵀy = 560 + (0) = 560 ,      nL ≥ 1680 .

## Certificate 13   Widths 0,0,2,4,5

### Basic value 480 and strengthened value 480

This profile has 3 positive cells, 48 types and 6 nontrivial moments. Here is a primal solution of the strengthened problem with zero weights omitted.

       u   r   X   l   lX

       00005   5   22/3   0   0

       00023   5   40/3   8   320/3

       00050   5   8/3   0   0

       00122   5   80   4   320

       00302   5   20/3   8   160/3

    22=1    23=-1    24=1/3    34=4/3

Only nonzero multipliers are listed. A pair jk denotes a moment, T a retention cap and F a first-moment cap. All 5 used types are among the 9 tight dual columns.

    bᵀy = 480 + (0) = 480 ,      nL ≥ 1440 .

## Certificate 14   Widths 0,0,3,3,5

### Basic value 440 and strengthened value 440

This profile has 3 positive cells, 52 types and 6 nontrivial moments. Here is a primal solution of the strengthened problem with zero weights omitted.

       u   r   X   l   lX

       00005   5   6   0   0

       00050   5   2   0   0

       00113   5   20   6   120

       00122   5   40   4   160

       00212   5   40   4   160

       00500   5   2   0   0

    23=-2    24=4/3    34=4/3

Only nonzero multipliers are listed. A pair jk denotes a moment, T a retention cap and F a first-moment cap. All 6 used types are among the 10 tight dual columns.

    bᵀy = 440 + (0) = 440 ,      nL ≥ 1320 .

## Certificate 15   Widths 0,0,3,4,4

### Basic value 400 and strengthened value 400

This profile has 3 positive cells, 52 types and 6 nontrivial moments. Here is a primal solution of the strengthened problem with zero weights omitted.

       u   r   X   l   lX

       00005   5   4   0   0

       00050   5   4   0   0

       00122   5   60   4   240

       00212   5   20   4   80

       00221   5   20   4   80

       00500   5   2   0   0

    23=1/2    24=1/2    34=1/2

Only nonzero multipliers are listed. A pair jk denotes a moment, T a retention cap and F a first-moment cap. All 6 used types are among the 6 tight dual columns.

    bᵀy = 400 + (0) = 400 ,      nL ≥ 1200 .

## Certificate 16   Widths 0,1,1,1,8

### Basic value 600 and strengthened value 600

This profile has 4 positive cells, 31 types and 7 nontrivial moments. Here is a primal solution of the strengthened problem with zero weights omitted.

       u   r   X   l   lX

       00005   5   38   0   0

       00011   2   40   2   80

       00101   2   40   2   80

       00113   5   20   6   120

       01001   2   40   2   80

       01013   5   20   6   120

       01103   5   20   6   120

    12=-6    13=-6    14=2    23=-6    24=2    34=2

Only nonzero multipliers are listed. A pair jk denotes a moment, T a retention cap and F a first-moment cap. All 7 used types are among the 7 tight dual columns.

    bᵀy = 600 + (0) = 600 ,      nL ≥ 2400 .

## Certificate 17   Widths 0,1,1,2,7

### Basic value 1640/3 and strengthened value 1640/3

This profile has 4 positive cells, 51 types and 8 nontrivial moments. Here is a primal solution of the strengthened problem with zero weights omitted.

       u   r   X   l   lX

       00005   5   50/3   0   0

       00023   5   10   8   80

       00032   5   10/3   8   80/3

       00113   5   30   6   180

       01013   5   30   6   180

       01103   5   10   6   60

       01112   5   10   2   20

    12=-2    13=-2    14=4/3    23=-2    24=4/3    34=4/3

Only nonzero multipliers are listed. A pair jk denotes a moment, T a retention cap and F a first-moment cap. All 7 used types are among the 9 tight dual columns.

    bᵀy = 1640/3 + (0) = 1640/3 ,      nL ≥ 6560/3 .

## Certificate 18   Widths 0,1,1,3,6

### Basic value 520 and strengthened value 520

This profile has 4 positive cells, 56 types and 8 nontrivial moments. Here is a primal solution of the strengthened problem with zero weights omitted.

       u   r   X   l   lX

       00005   5   10   0   0

       00023   5   10   8   80

       00032   5   10   8   80

       00113   5   20   6   120

       00122   5   10   4   40

       01013   5   20   6   120

       01022   5   10   4   40

       01112   5   20   2   40

    12=-2    13=-2    14=4/3    23=-2    24=4/3    34=4/3

Only nonzero multipliers are listed. A pair jk denotes a moment, T a retention cap and F a first-moment cap. All 8 used types are among the 10 tight dual columns.

    bᵀy = 520 + (0) = 520 ,      nL ≥ 2080 .

## Certificate 19   Widths 0,1,1,4,5

### Basic value 440 and strengthened value 440

This profile has 4 positive cells, 56 types and 8 nontrivial moments. Here is a primal solution of the strengthened problem with zero weights omitted.

       u   r   X   l   lX

       00005   5   10   0   0

       00032   5   20   8   160

       00122   5   30   4   120

       01022   5   30   4   120

       01112   5   20   2   40

    12=4/3    14=-2/3    23=-2/3    34=4/3

Only nonzero multipliers are listed. A pair jk denotes a moment, T a retention cap and F a first-moment cap. All 5 used types are among the 8 tight dual columns.

    bᵀy = 440 + (0) = 440 ,      nL ≥ 1760 .

## Certificate 20   Widths 0,1,2,2,6

### Basic value 480 and strengthened value 480

This profile has 4 positive cells, 76 types and 9 nontrivial moments. Here is a primal solution of the strengthened problem with zero weights omitted.

       u   r   X   l   lX

       00005   5   10   0   0

       00113   5   30   6   180

       00122   5   10   4   40

       00212   5   10   4   40

       01013   5   10   6   60

       01022   5   10   4   40

       01103   5   10   6   60

       01112   5   10   2   20

       01202   5   10   4   40

    12=-2    13=-2    14=4/3    23=-2    24=4/3    34=4/3

Only nonzero multipliers are listed. A pair jk denotes a moment, T a retention cap and F a first-moment cap. All 9 used types are among the 13 tight dual columns.

    bᵀy = 480 + (0) = 480 ,      nL ≥ 1920 .

## Certificate 21   Widths 0,1,2,3,5

### Basic value 360 and strengthened value 360

This profile has 4 positive cells, 81 types and 9 nontrivial moments. Here is a primal solution of the strengthened problem with zero weights omitted.

       u   r   X   l   lX

       00005   5   10   0   0

       00122   5   45   4   180

       00302   5   5   8   40

       01022   5   15   4   60

       01112   5   30   2   60

       01202   5   5   4   20

    12=4/9    14=-2/3    22=4/9    23=-14/9    24=8/9    34=4/3

Only nonzero multipliers are listed. A pair jk denotes a moment, T a retention cap and F a first-moment cap. All 6 used types are among the 11 tight dual columns.

    bᵀy = 360 + (0) = 360 ,      nL ≥ 1440 .

## Certificate 22   Widths 0,1,2,4,4

### Basic value 2440/7 and strengthened value 2440/7

This profile has 4 positive cells, 81 types and 9 nontrivial moments. Here is a primal solution of the strengthened problem with zero weights omitted.

       u   r   X   l   lX

       00005   5   30/7   0   0

       00050   5   30/7   0   0

       00122   5   330/7   4   1320/7

       00311   5   30/7   6   180/7

       01022   5   120/7   4   480/7

       01112   5   90/7   2   180/7

       01121   5   90/7   2   180/7

       01211   5   50/7   2   100/7

    12=-4/7    13=1/7    14=1/7    22=5/7    23=1/7    24=1/7    34=6/7

Only nonzero multipliers are listed. A pair jk denotes a moment, T a retention cap and F a first-moment cap. All 8 used types are among the 10 tight dual columns.

    bᵀy = 2440/7 + (0) = 2440/7 ,      nL ≥ 9760/7 .

## Certificate 23   Widths 0,1,3,3,4

### Basic value 305 and strengthened value 305

This profile has 4 positive cells, 86 types and 9 nontrivial moments. Here is a primal solution of the strengthened problem with zero weights omitted.

       u   r   X   l   lX

       00005   5   17/4   0   0

       00050   5   9/4   0   0

       00122   5   95/4   4   95

       00212   5   95/4   4   95

       00221   5   15/4   4   15

       00500   5   9/4   0   0

       01112   5   30   2   60

       01121   5   10   2   20

       01211   5   10   2   20

    12=-1/8    13=-1/8    14=-1/8    23=1/2    24=1/2    34=1/2

Only nonzero multipliers are listed. A pair jk denotes a moment, T a retention cap and F a first-moment cap. All 9 used types are among the 9 tight dual columns.

    bᵀy = 305 + (0) = 305 ,      nL ≥ 1220 .

## Certificate 24   Widths 0,2,2,2,5

### Basic value 320 and strengthened value 320

This profile has 4 positive cells, 106 types and 10 nontrivial moments. Here is a primal solution of the strengthened problem with zero weights omitted.

       u   r   X   l   lX

       00005   5   10   0   0

       00122   5   20   4   80

       01112   5   40   2   80

       01202   5   20   4   80

       02012   5   20   4   80

    11=5/6    12=-1/3    13=-1/3    14=1/2    22=5/6    23=-1/3    24=1/2    33=5/6    34=1/2

Only nonzero multipliers are listed. A pair jk denotes a moment, T a retention cap and F a first-moment cap. All 5 used types are among the 23 tight dual columns.

    bᵀy = 320 + (0) = 320 ,      nL ≥ 1280 .

## Certificate 25   Widths 0,2,2,3,4

### Basic value 2080/7 and strengthened value 2080/7

This profile has 4 positive cells, 111 types and 10 nontrivial moments. Here is a primal solution of the strengthened problem with zero weights omitted.

       u   r   X   l   lX

       00005   5   32/7   0   0

       00050   5   18/7   0   0

       00122   5   100/7   4   400/7

       00311   5   20/3   6   40

       01022   5   100/7   4   400/7

       01112   5   320/7   2   640/7

       01121   5   40/7   2   80/7

       02111   5   100/7   2   200/7

       03011   5   40/21   6   80/7

    11=5/7    12=-4/7    13=1/7    14=1/7    22=5/7    23=1/7    24=1/7    34=6/7

Only nonzero multipliers are listed. A pair jk denotes a moment, T a retention cap and F a first-moment cap. All 9 used types are among the 14 tight dual columns.

    bᵀy = 2080/7 + (0) = 2080/7 ,      nL ≥ 8320/7 .

## Certificate 26   Widths 0,2,3,3,3

### Basic value 250 and strengthened value 250

This profile has 4 positive cells, 116 types and 10 nontrivial moments. Here is a primal solution of the strengthened problem with zero weights omitted.

       u   r   X   l   lX

       00005   5   5/2   0   0

       00050   5   5/2   0   0

       00122   5   15/2   4   30

       00212   5   15/2   4   30

       00221   5   15/2   4   30

       00500   5   5/2   0   0

       01112   5   20   2   40

       01121   5   20   2   40

       01211   5   20   2   40

       02111   5   20   2   40

    11=5/8    12=-1/8    13=-1/8    14=-1/8    23=1/2    24=1/2    34=1/2

Only nonzero multipliers are listed. A pair jk denotes a moment, T a retention cap and F a first-moment cap. All 10 used types are among the 10 tight dual columns.

    bᵀy = 250 + (0) = 250 ,      nL ≥ 1000 .

## Certificate 27   Widths 1,1,1,1,7

### Basic value 1520/3 and strengthened value 1520/3

This profile has 5 positive cells, 58 types and 11 nontrivial moments. Here is a primal solution of the strengthened problem with zero weights omitted.

       u   r   X   l   lX

       00005   5   50/3   0   0

       00113   5   40/3   6   80

       01013   5   40/3   6   80

       01103   5   40/3   6   80

       01112   5   10/3   2   20/3

       10013   5   40/3   6   80

       10103   5   40/3   6   80

       10112   5   10/3   2   20/3

       11003   5   40/3   6   80

       11012   5   10/3   2   20/3

       11102   5   10/3   2   20/3

    01=-2    02=-2    03=-2    04=4/3    12=-2    13=-2    14=4/3    23=-2    24=4/3    34=4/3

Only nonzero multipliers are listed. A pair jk denotes a moment, T a retention cap and F a first-moment cap. All 11 used types are among the 11 tight dual columns.

    bᵀy = 1520/3 + (0) = 1520/3 ,      nL ≥ 7600/3 .

## Certificate 28   Widths 1,1,1,2,6

### Basic value 440 and strengthened value 440

This profile has 5 positive cells, 90 types and 12 nontrivial moments. Here is a primal solution of the strengthened problem with zero weights omitted.

       u   r   X   l   lX

       00005   5   10   0   0

       00023   5   10   8   80

       00113   5   10   6   60

       01022   5   10   4   40

       01103   5   10   6   60

       01112   5   10   2   20

       10013   5   10   6   60

       10112   5   20   2   40

       11003   5   10   6   60

       11012   5   10   2   20

    01=-2    02=-2    03=-2    04=4/3    12=-2    13=-2    14=4/3    23=-2    24=4/3    34=4/3

Only nonzero multipliers are listed. A pair jk denotes a moment, T a retention cap and F a first-moment cap. All 10 used types are among the 16 tight dual columns.

    bᵀy = 440 + (0) = 440 ,      nL ≥ 2200 .

## Certificate 29   Widths 1,1,1,3,5

### Basic value 320 and strengthened value 320

This profile has 5 positive cells, 96 types and 12 nontrivial moments. Here is a primal solution of the strengthened problem with zero weights omitted.

       u   r   X   l   lX

       00005   5   10   0   0

       00032   5   10   8   80

       00122   5   10   4   40

       01022   5   10   4   40

       01112   5   20   2   40

       10022   5   10   4   40

       10112   5   20   2   40

       11012   5   20   2   40

    01=-2/3    03=-2    04=4/3    12=4/3    13=-2/3    24=-2/3    34=4/3

Only nonzero multipliers are listed. A pair jk denotes a moment, T a retention cap and F a first-moment cap. All 8 used types are among the 14 tight dual columns.

    bᵀy = 320 + (0) = 320 ,      nL ≥ 1600 .

## Certificate 30   Widths 1,1,1,4,4

### Basic value 2160/7 and strengthened value 2160/7

This profile has 5 positive cells, 96 types and 12 nontrivial moments. Here is a primal solution of the strengthened problem with zero weights omitted.

       u   r   X   l   lX

       00005   5   30/7   0   0

       00050   5   30/7   0   0

       00122   5   150/7   4   600/7

       01022   5   150/7   4   600/7

       01112   5   30/7   2   60/7

       01121   5   30/7   2   60/7

       10022   5   150/7   4   600/7

       10112   5   30/7   2   60/7

       10121   5   30/7   2   60/7

       11012   5   30/7   2   60/7

       11021   5   30/7   2   60/7

       11111   5   80/7   0   0

    01=-4/7    02=-4/7    03=1/7    04=1/7    12=-4/7    13=1/7    14=1/7    23=1/7    24=1/7    34=6/7

Only nonzero multipliers are listed. A pair jk denotes a moment, T a retention cap and F a first-moment cap. All 12 used types are among the 12 tight dual columns.

    bᵀy = 2160/7 + (0) = 2160/7 ,      nL ≥ 10800/7 .

## Certificate 31   Widths 1,1,2,2,5

### Basic value 280 and strengthened value 280

This profile has 5 positive cells, 128 types and 13 nontrivial moments. Here is a primal solution of the strengthened problem with zero weights omitted.

       u   r   X   l   lX

       00005   5   10   0   0

       00122   5   10   4   40

       00212   5   10   4   40

       01022   5   10   4   40

       01112   5   10   2   20

       01202   5   10   4   40

       10112   5   30   2   60

       11012   5   10   2   20

       11102   5   10   2   20

    01=-1/3    02=-1/3    03=-1/3    04=1/2    12=-1/3    13=-1/3    14=1/2    22=5/6    23=-1/3    24=1/2    33=5/6    34=1/2

Only nonzero multipliers are listed. A pair jk denotes a moment, T a retention cap and F a first-moment cap. All 9 used types are among the 27 tight dual columns.

    bᵀy = 280 + (0) = 280 ,      nL ≥ 1400 .

## Certificate 32   Widths 1,1,2,3,4

### Basic value 1800/7 and strengthened value 1800/7

This profile has 5 positive cells, 134 types and 13 nontrivial moments. Here is a primal solution of the strengthened problem with zero weights omitted.

       u   r   X   l   lX

       00005   5   32/7   0   0

       00050   5   18/7   0   0

       00122   5   100/7   4   400/7

       00212   5   60/7   4   240/7

       01022   5   10   4   40

       01112   5   80/7   2   160/7

       01211   5   60/7   2   120/7

       10022   5   30/7   4   120/7

       10112   5   120/7   2   240/7

       10121   5   40/7   2   80/7

       10211   5   20/7   2   40/7

       11012   5   60/7   2   120/7

       11111   5   80/7   0   0

    01=-4/7    02=-4/7    03=1/7    04=1/7    12=-4/7    13=1/7    14=1/7    22=5/7    23=1/7    24=1/7    34=6/7

Only nonzero multipliers are listed. A pair jk denotes a moment, T a retention cap and F a first-moment cap. All 13 used types are among the 17 tight dual columns.

    bᵀy = 1800/7 + (0) = 1800/7 ,      nL ≥ 9000/7 .

## Certificate 33   Widths 1,1,3,3,3

### Basic value 210 and strengthened value 210

This profile has 5 positive cells, 140 types and 13 nontrivial moments. Here is a primal solution of the strengthened problem with zero weights omitted.

       u   r   X   l   lX

       00005   5   5/2   0   0

       00050   5   5/2   0   0

       00122   5   15/2   4   30

       00212   5   15/2   4   30

       00221   5   15/2   4   30

       00500   5   5/2   0   0

       01112   5   10   2   20

       01121   5   10   2   20

       01211   5   10   2   20

       10112   5   10   2   20

       10121   5   10   2   20

       10211   5   10   2   20

       11111   5   20   0   0

    01=-3/4    02=-1/8    03=-1/8    04=-1/8    12=-1/8    13=-1/8    14=-1/8    23=1/2    24=1/2    34=1/2

Only nonzero multipliers are listed. A pair jk denotes a moment, T a retention cap and F a first-moment cap. All 13 used types are among the 13 tight dual columns.

    bᵀy = 210 + (0) = 210 ,      nL ≥ 1050 .

## Certificate 34   Widths 1,2,2,2,4

### Basic value 260 and strengthened value 260

This profile has 5 positive cells, 172 types and 14 nontrivial moments. Here is a primal solution of the strengthened problem with zero weights omitted.

       u   r   X   l   lX

       00005   5   5   0   0

       00122   5   5/3   4   20/3

       00221   5   10/3   4   40/3

       01031   5   5/3   6   10

       01112   5   35   2   70

       01202   5   10/3   4   40/3

       02111   5   10   2   20

       10022   5   10   4   40

       10202   5   25/3   4   100/3

       10301   5   5/3   6   10

       11012   5   5/3   2   10/3

       11111   5   55/3   0   0

       12002   5   10   4   40

    01=-1/3    02=-1/3    03=-1/3    04=1/2    11=5/6    12=-1/3    13=-1/3    14=1/2    22=5/6    23=-1/3    24=1/2    33=5/6    34=1/2

Only nonzero multipliers are listed. A pair jk denotes a moment, T a retention cap and F a first-moment cap. All 13 used types are among the 39 tight dual columns.

    bᵀy = 260 + (0) = 260 ,      nL ≥ 1300 .

## Certificate 35   Widths 1,2,2,3,3

### Basic value 1440/7 and strengthened value 1440/7

This profile has 5 positive cells, 178 types and 14 nontrivial moments. Here is a primal solution of the strengthened problem with zero weights omitted.

       u   r   X   l   lX

       00005   5   20/7   0   0

       00050   5   20/7   0   0

       00122   5   10   4   40

       00212   5   10/7   4   40/7

       00311   5   20/7   6   120/7

       01022   5   20/7   4   80/7

       01112   5   50/7   2   100/7

       01211   5   10   2   20

       02021   5   60/7   4   240/7

       02111   5   80/7   2   160/7

       10121   5   10   2   20

       11012   5   10   2   20

       11111   5   30   0   0

    01=-4/7    02=-4/7    03=1/7    04=1/7    11=5/7    12=-4/7    13=1/7    14=1/7    22=5/7    23=1/7    24=1/7    34=6/7

Only nonzero multipliers are listed. A pair jk denotes a moment, T a retention cap and F a first-moment cap. All 13 used types are among the 22 tight dual columns.

    bᵀy = 1440/7 + (0) = 1440/7 ,      nL ≥ 7200/7 .

## Certificate 36   Widths 2,2,2,2,3

### Basic value 640/3 and strengthened value 220

This profile has 5 positive cells, 222 types and 15 nontrivial moments. Here is a primal solution of the strengthened problem with zero weights omitted.

       u   r   X   l   lX

       00005   5   3   0   0

       00131   5   637/283   6   3822/283

       00212   5   1160/283   4   4640/283

       01022   5   2236/283   4   8944/283

       01301   5   761/849   6   1522/283

       02201   5   971/283   4   3884/283

       03011   5   930/283   6   5580/283

       03020   5   269/283   8   2152/283

       10211   5   1877/283   2   3754/283

       10310   5   297/283   6   1782/283

       11102   5   4231/283   2   8462/283

       11111   5   13764/283   0   0

       13001   5   364/283   6   2184/283

       20012   5   863/283   4   3452/283

       20021   5   1244/283   4   4976/283

       31001   5   3553/849   6   7106/283

    00=1    11=1    22=1    33=1    44=1    T4=-20

Only nonzero multipliers are listed. A pair jk denotes a moment, T a retention cap and F a first-moment cap. All 16 used types are among the 117 tight dual columns.

    bᵀy = 280 + (-60) = 220 ,      nL ≥ 1100 .
