# 605　Separation by two directed counts

Zijia Zhang　·　2026-12-23　·　Working paper, not peer reviewed. Directed by the author with research, proof and writing assistance from ChatGPT.

### Monochromatic rows at a fixed pentagon

Fix a pentagon in a hypothetical Moore graph of degree 57 and diameter two. Consider two admissible colourings of its external neighbourhood. Write M and M′ for the numbers of far vertices seeing just one colour in the respective assignments. Each count is at most 550.

> **If the two colourings are inequivalent, both 4M+3M′ and 3M+4M′ are at most 3650. In particular their sum of counts is at most 1042. A total of at least 1043 forces a unique matching and identical monochromatic sets.**

We retain three quarters of the cost of mixed rows for each old colour and count the full new cost on old monochromatic rows. Reversing the roles constrains how the losses can be divided.

A parametric appendix identifies the optimal coefficient for a specified relaxation. The formal graph proof is independent of the optimizer.

## 01   Identifying colours from two counts

Consider hypothetical observations 535 and 510. Both are below the single-colouring restoration threshold of 536. Their sum also misses the earlier comparison threshold of 1061. Weight the larger observation by four and the smaller by three. The result is 3670, so the two colourings would have to be equivalent at the same pentagon. Equivalence forces equal counts, ruling out this pair.

A closer example is 535 and 504. The total is only 1039 but the weighted count reaches 3652. A test based only on the total misses this exclusion. Given M, the full comparison for an inequivalent partner uses both floors below.

    M′ ≤ min( ⌊(3650−4M)/3⌋ , ⌊(3650−3M)/4⌋ ) .

For different pentagons even the common domain of far vertices used in the first step is no longer automatic.

## 02   The geometric hypotheses

Let A be the adjacency matrix of a simple undirected graph on 3250 vertices. We use regularity of degree 57 and the identity below, with J the all-ones matrix. Off the diagonal it says that adjacent vertices have no common neighbour and nonadjacent distinct vertices have exactly one.

    A² + A = 56 I + J .

Write C for the pentagon, R for external vertices adjacent to C and F for the rest. Their sizes are 5, 275 and 2970. An external vertex meets at most one cycle vertex, since two would produce a triangle or a second path of length two. Each cycle vertex contributes 55 rim vertices.

The unique two-step routes to the five cycle vertices give a far vertex five rim neighbours. A rim vertex has two rim neighbours leading to the two nonadjacent cycle groups. Its remaining 54 edges lead to F.

## 03   Two partitions of one domain

Partition the rim into five classes Wᵢ with eleven points per group per class. Both ends of every internal rim edge must have the same colour. Each far vertex defines a row of five rim neighbours. Put it in Pᵢ if all five lie in Wᵢ. Write B for the disjoint union of these blocks and Q for the remaining far vertices. Primes denote the second colouring.

    M = |B| ,     δᵢ = 110 − |Pᵢ| ,     D = Σᵢ δᵢ = 550 − M .

In the formalization one labelling records the core, rim colours and far types. LocalData places monochromatic rows in their blocks and allows at most four occurrences of any colour on a mixed row. Equality of core indicators fixes the rim indicator AC−2C and hence fixes F.

We compare any two assignments meeting these conditions without optimizing over pentagons.

## 04   Second moments on the rim

Take a union U of connected components of the rim graph. Call such a set stable. If U has a points per group, let t be the restriction of AU to F, extended by zero elsewhere. We identify sets with indicators. Stability gives AU equal to 2U on R and to the constant a on C. Hence

    Σ t = 270a ,     Σ t² = 56·5a + 25a² − 10a − 20a − 5a² .

The first count enumerates edges from U to F. For the second, evaluate the inner product of U and A²U. The term −10a comes from the inner product with AU in the matrix identity. Remove the squared contributions on R and C. Subtract the first moment to obtain the ordered-pair identity.

    φ(t) = t(t−1) ,                 Σ φ(t) = 20a(a−1) .

For a colour class each monochromatic row contributes twenty and all remaining terms are nonnegative. This proves the block cap of 110 and nonnegativity of every δᵢ.

## 05   Why an intersection is balanced

The intersection U of two classes is stable. Temporarily allow its five group counts d to be unequal and write N for its size. Evaluate A²U on the pentagon. The two adjacent cycle vertices contribute Hd, with H the cycle adjacency operator. Rim neighbours contribute 2d. The matrix identity yields

    (3I + H)d = N 1 .

Subtract the constant solution. Three times the absolute value at each coordinate is at most the sum of the two neighbouring absolute values. A coordinate of maximum magnitude must therefore vanish. This proves divisibility by five. Write aᵢⱼ for the intersection size divided by five.

    Uᵢⱼ = Wᵢ ∩ W′ⱼ ,      Σⱼ aᵢⱼ = Σᵢ aᵢⱼ = 11 .

Width eleven forces identical classes by inclusion and equal size, so their blocks agree. We concentrate on split rows of the width matrix, those whose entries are at most ten.

## 06   Local variables for an old colour

Fix an old colour i and suppress the first index on its widths. At a far vertex x let r be its multiplicity and uⱼ the multiplicity in intersection j. Define vⱼ by counting ordered pairs from intersection j to its complement inside this old colour.

    r = Σ uⱼ ,     vⱼ = uⱼ(r−uⱼ) ,     c = Σ vⱼ = φ(r) − Σ φ(uⱼ) .

Apply Section 4 to the whole colour, the intersection and its stable complement. Subtraction gives the exact sum of vⱼ. Polarizing on two disjoint intersections also gives the product moment between distinct columns.

    b(a) = a(11−a) ,   s = Σ b(aⱼ) ,    Σₓ vⱼ = 20b(aⱼ) ,    Σₓ c = 20s .

    Σₓ uⱼuₖ = 20aⱼaₖ     (j ≠ k) .

No rainbow assumption has been made on mixed rows. Replacing r by one on them would discard precisely the cross terms we need.

## 07   Repetitions and retention

Let Rᵢ(x) be the old ordered repetition count on old mixed rows. It is φ(r) for r below five and zero for r equal to five. We suppress i and x when clear. Use p for the old block indicator and p′ⱼ for the new block indicators.

    wⱼ = φ(uⱼ) − 20 p p′ⱼ ,     e = Σ wⱼ ,     Σₓ Rᵢ = 20δᵢ .

If the row lies in both specified blocks all five positions lie in their intersection. Subtraction removes exactly twenty. In every other case wⱼ is an ordinary nonnegative repetition count. Write oⱼ for the overlap size.

    εⱼ = aⱼ(aⱼ−1) − oⱼ ,     Σₓ wⱼ = 20 εⱼ ≥ 0 .

At width two the ten rim points cannot contain the five disjoint closed triples around five neighbours of one far vertex. Thus oⱼ vanishes and εⱼ equals two.

## 08   Allocating new repetitions

The price for old colour i is its old repetition count plus all new repetitions when the row belongs to the old block i. A row monochromatic only in the old colouring assigns its new repetitions to a unique old colour.

    ℓᵢ = Rᵢ + p Σⱼ R′ⱼ ,     Lᵢ = Σₓ ℓᵢ ,     Σᵢ Lᵢ ≤ 20(D+D′) .

       p   B′   ℓ   c+e   e

       0   0,1   φ(r)   ℓ   ≤ ℓ

       1   0   Σ φ(uⱼ)   20   ℓ

       1   1   0   0   0

Here B′ is the new monochromatic indicator. Even on a newly monochromatic row the old multiplicity in the first case can be less than five. In the middle case r is five, so intersection counts are the new colour counts. In the last case exactly one intersection is used.

These three cases suffice for the local inequalities below.

## 09   Why discount the old term

Run the allocation in both directions. A row mixed on both sides pays its old repetitions forward and its new repetitions backward. If exactly one side is monochromatic, the mixed repetitions appear in both directions. This suggests assigning different coefficients to the old and transferred costs.

    Tᵢ = Σₓ τᵢ ,       τᵢ = 4ℓᵢ − Rᵢ ,       Σᵢ Tᵢ ≤ 60D + 80D′ .

A multiplicity below five gives three times the old price. An old monochromatic row keeps four times the new price. Every term is nonnegative. We shall prove a forward total of at least four thousand whenever there is a split and the sum of counts exceeds 1020.

Using the bound in both directions preserves two distinct weighted tests, including one that can rule out unequal counts even below the threshold on their sum.

## 10   Support size and active colours

Let n be the number of positive entries in a width row and h the number of split old colours. An entry of eleven fills a column, forcing every other entry there to zero. Removing all intact rows and their columns leaves an h by h nonnegative integer matrix with line sums eleven.

    2 ≤ n ≤ h ≤ 5 .

In particular a split in one direction entails a split in the other. The formal proof also avoids rearranging a matrix. For each positive entry of a chosen split row, the entire mass eleven of its column comes from split rows. Summing over those columns costs at most the total mass 11h of the split rows.

For the largest entry m in a split row we have m at least three. When m is at most nine we prove nT at least four thousand, retaining T at least 1400 when n is at most three.

## 11   Three inequalities for one cell

Fix column j and abbreviate its multiplicity by t, the product t(r−t) by v and its wⱼ by w. Each cross pair from this cell has a reverse pair, so 2v is at most c. We claim the following pointwise bounds.

    40v ≤ 12c + 3τ .

    42v ≤ 12c + 3τ + 6φ(r−t) .

    10v + 9(e−w) ≤ 2c + 3τ .

For r below five, τ equals 3(c+e). The first two right sides are at least 21c. The third follows from 10v at most 5c and nonnegativity of w. When both assignments are monochromatic the left sides vanish.

The remaining case has r equal to five with a new split. Here c+e is twenty and τ equals 4e. Substitution reduces the claims to one-variable tests.

## 12   Checking the constants

The first inequality now asks for 40v at most 240, and the largest integer product is six. The second asks for 21v at most 120 plus 3φ(5−t). The third reduces to 10v at most 40 plus 9φ(t) plus e. Use e at least φ(t).

       t   v   21v   120+3φ(5−t)   10v   40+10φ(t)

       0   0   0   180   0   40

       1   4   84   156   40   40

       2   6   126   138   60   60

       3   6   126   126   60   100

       4   4   84   120   40   160

       5   0   0   120   0   240

Only the second test uses a complement correction. It raises the coefficient from forty to forty-two, with little cost in some profiles. At width nine the complement has width two, contributing only forty ordered repetitions over the entire far domain.

## 13   Summing the cell tests

Let m be the selected width and E the sum of all ε. Sum Section 11 over the far vertices using the moment identities and stability of the complement. The resulting estimates hold for any cell, though we usually select a largest one.

    3T ≥ 800 b(m) − 240s .

    3T ≥ 840 b(m) − 240s − 120φ(11−m) .

    3T ≥ 200 b(m) + 180(E−εⱼ) − 40s .

The second improves on the first when b(m) exceeds three times the complement factorial. At width nine the gain in the right side is 480, increasing the bound on T by 160. At width six the second is weaker. We keep both.

The third is useful with several small cells. Only excess outside the chosen cell matters, so we may exploit the exact contribution from cells of width two without knowing retention in the selected one.

## 14   Largest widths from five to nine

For every positive integer x, nonnegativity of (x−2)(x−3) gives b(x) at most 6x+6. Keep the chosen cell exact and apply this estimate to the other positive entries. A second estimate retains just the largest factorial.

    s ≤ min( 60+6n+b(m)−6m , 110−m(m−1) ) .

Insert the upper bound in the first two tests of Section 13. The entries below are lower bounds for nT, rounded down. Blank entries have nm below eleven or m+n above twelve.

       m / n   2   3   4   5

       5   —   5280   5120   4000

       6   5440   6720   7040   8000

       7   5653   7040   8106   10133

       8   5280   6480   8640   —

       9   4160   5760   —   —

For width nine and support two the first bound alone gives only 3840. The complement raises it to 4160. Every entry with support at most three also gives T at least 1400.

## 15   Using several cells together

When widths are dispersed, one-cell bounds can waste cross terms. Let K be the columns of width at least three, with cardinality k. At a far vertex take v in K and w outside K to define Z.

    Z = Σⱼ∈K vⱼ + Σⱼ∉K wⱼ ,     Y = Σⱼ∈K b(aⱼ) + 2·#{j : aⱼ=2} .

Widths zero and one contribute no repetitions. For width two the closed-triple argument fixes all repetitions. Consequently the sum of Z is at least 20Y, with equality here.

For k at least two the estimate below uses a factor of twenty. It comes from multiplying a fivefold local inequality by four so that both price regimes have integral coefficients.

    20 Z ≤ 4k c + (5+k) τ .

## 16   Why two large cells matter

Unless the old colour fills the row, Z is bounded by c+e, equal to the price ℓ. Now τ is 3ℓ. The coefficient 3(5+k) is at least twenty-one for k at least two and covers 20Z. If both colourings are monochromatic all measured terms vanish.

Suppose the old colour fills the row but new colours split it. Use the following inequality term by term. The right side exceeds the left by 2(t−1)(t−2). This gives Z at most e+4k.

    t(5−t) ≤ φ(t)+4 .

Here c+e is twenty and τ is 4e. Substitution gives 4kc+(5+k)τ exactly 80k+20e. This exhausts the cases. Summation yields

    (5+k)T ≥ 400Y − 80k s .

With only one large cell the mixed branch has coefficient eighteen. We handle it separately.

## 17   Exhausting the small widths

Suppose the maximum is three or four, and d entries are four. There are k−d threes, 11−n−2k−d twos and 2n+k+d−11 ones. All counts must be nonnegative.

    s = 88+2n−2k−4d ,     Y = 22−2n+20k+2d .

For k equal to one, every other positive width is one or two. There are 12−n−m twos. Twice this number is a lower bound on E less the selected ε.

    3T ≥ 200 b(m) + 360(12−n−m) − 40s .

Only two profiles have k equal to one. Widths 2,2,2,2,3 give T at least 800. Widths 1,2,2,2,4 give T at least 1000. The former controls the case of full support.

## 18   Rational bounds for the small cases

For k at least two, substitute the expressions for s and Y into Section 16. Each row represents one multiset of widths. Fractions are kept exact.

       n   k   d   s   T ≥   nT ≥

       3   3   2   80   1600   4800

       4   2   1   88   8320/7   33280/7

       4   2   2   84   9760/7   39040/7

       4   3   0   90   1000   4000

       4   3   1   86   1220   4880

       5   2   0   94   5760/7   28800/7

       5   2   1   90   7200/7   36000/7

       5   2   2   86   8640/7   43200/7

       5   3   0   92   840   4200

Together with the larger-width tests this proves nT at least four thousand on every split row with maximum at most nine. Also T is at least 1400 if the support is at most three. This extra information offsets one width-ten cell among three split colours.

## 19   The two remainders at width ten

Fix an intersection of width ten. Write t for its multiplicity and r,r′ for those of the two corresponding colours. On each side just five rim points remain outside the intersection. Each remainder is stable. A neighbour of a far vertex in that remainder uses a closed triple inside it.

Two such neighbours cannot be adjacent because that would give a triangle through the far vertex. They cannot share a rim neighbour either, as this would give a quadrangle. Two disjoint triples cannot fit inside five points. Therefore

    0 ≤ r−t ≤ 1 ,           0 ≤ r′−t ≤ 1 .

This gives more pointwise information than the moments alone. When both r and r′ are five the intersection must itself contain all five positions. The two intervals alone would incorrectly allow t equal to four.

## 20   The actual loss of a matched pair

Let H indicate the symmetric difference of these two specific blocks. To avoid charging any other colour, use only the original repetitions R and R′ of the two corresponding colours. The key inequality is

    2t(r−t) + 2t(r′−t) + 4H ≤ R + R′ .

If both multiplicities are below five, H vanishes and the factorial addition formula suffices twice. If both are five every term vanishes. If only r equals five then t and r′ must both be four. The left side is eight plus four and the right side is φ(4), exactly equal. The reversed case is identical.

Each product sums to two hundred. Writing Δ for the size of the symmetric difference and d for the combined deficit of the two colours, we obtain

    800 + 4Δ ≤ 20d ,        d ≥ 40 .

The lower bound uses a pair of colours across the two assignments. It gives no such lower bound on either assignment separately.

## 21   Equality, intersections and two cells

If d equals forty the symmetric difference is empty. The two blocks have equal size, both deficient by twenty, retaining the same ninety vertices. In general let o denote the intersection size. Substituting Δ equal to 220−d−2o yields the stability estimate

    o ≥ 210−3d ,      Δ ≤ 5(d−40) .

       d   40   41   42   43   44   45

       o ≥   90   87   84   81   78   75

       Δ ≤   0   5   10   15   20   25

Two width-ten cells can share neither a row nor a column. Their four deficits come from two distinct colours on each side and sum to at least eighty. It follows immediately that M plus M′ is at most 1020.

Below we assume a total of at least 1021. Otherwise both weighted deficits are at least three times eighty by nonnegativity, already exceeding the required two hundred.

## 22   The directed price of an exception

A row containing a ten has just one other positive cell, of width one. Let t be the small-cell multiplicity at a far vertex. The closed-triple argument gives t at most one. With v=t(r−t) we have

    10v ≤ 2c+3ℓ .

If the old colour does not fill the row, twice v is at most c and c is at most ℓ. If the old colour fills the row and the new colours split it, v is at most four and c+ℓ is twenty. A common monochromatic row gives v zero. This checks the inequality in all cases.

For this profile s is twenty and the product sum for the small cell is two hundred. Summation gives 2000 at most 800+3L. Thus L is at least 400 and T is at least three times L.

    T ≥ 1200 .

Multiplication by the support size two is insufficient here. We must account for which other split rows can coexist with this one.

## 23   Aggregation by active size

With two split colours the remaining matrix has order two. A width ten forces a one elsewhere in its column and hence another ten in the remaining row. Section 21 rules this out. Both rows then satisfy nT at least four thousand with n equal to two.

With three split colours each ordinary row has support at most three and pays at least 1400. At most one exceptional row pays only 1200. In the worst case

    1200 + 1400 + 1400 = 4000 .

For h four or five an ordinary row satisfies hT at least nT. An exception satisfies hT at least 4800. Sum over the h rows and cancel positive h. Intact rows contribute nonnegative terms and do not compromise the bound.

    Σᵢ Tᵢ ≥ 4000 .

## 24   Weighted separation

By the budget, a split forces 60D+80D′ at least four thousand. Section 21 already handled totals at most 1020. The assignments have the same pentagon, so reversing them preserves the hypotheses and transposes the width matrix.

    3D+4D′ ≥ 200 ,          4D+3D′ ≥ 200 .

Add the two inequalities and use integrality of the deficits. The direction of rounding matters. Four hundred divided by seven exceeds 57, so the smallest possible integer is 58.

    D+D′ ≥ ⌈400/7⌉ = 58 ,      M+M′ ≤ 1042 .

Without a split every row contains one width eleven and the corresponding colours agree. The column sums give a permutation, unique because every class is nonempty. A block is determined by its rim class, so the monochromatic blocks are matched as well.

## 25   Integer pairs on the boundary

When the total equals 1042 substitute 1042−M for M′. One weighted bound gives M at least 518 and the other gives M at most 524. For equivalent assignments both counts equal 521, still in the interval.

       M   M′   D   D′   3D+4D′   4D+3D′

       518   524   32   26   200   206

       519   523   31   27   201   205

       520   522   30   28   202   204

       521   521   29   29   203   203

       522   520   28   30   204   202

       523   519   27   31   205   201

       524   518   26   32   206   200

These are arithmetic survivors. In the middle row counts alone cannot distinguish equivalence. At either end one directed budget is tight, so every loss in that budget must vanish.

A total of 1043 forces equivalence and hence even total, a contradiction. Two assignments each reaching 522 must have a unique matching.

## 26   Using one observed count

The third column takes the smaller of the two weighted floors. The second is the earlier total-only bound of study 604. The last row also gives a stronger result when there is a saturated reference. Every upper bound concerns an inequivalent partner.

       M   1060−M   weighted   603

       510   550   530   —

       518   542   524   —

       521   539   521   —

       522   538   520   —

       525   535   516   —

       530   530   510   —

       535   525   503   —

       550   510   483   450

For M at least 536, study 593 restores M to 550. Then study 603 puts the partner at most 415, or exactly 450 or 550. Our comparison rules out 550 for an inequivalent partner. The combined conclusion preserves the discrete gap of the earlier theorem.

## 27   A second proof at one sixth

The archive includes another proof with a less demanding discount. Set N equal to 6L less 20δ. This discounts old repetitions by one sixth and scales by six. Each split row with maximum width at most nine has nN at least six thousand. A ten gives N at least two thousand.

The pooled estimate now works even at k equal to one. The mixed coefficient changes from 3(5+k) to 5(5+k), with target thirty. A complement correction handles width nine. For h at least three a ten meets hN at least six thousand directly.

    5D+6D′ ≥ 300 ,     6D+5D′ ≥ 300 ,     D+D′ ≥ 55 .

Sharp605.joint closes this argument. The quarter version also excludes combined deficits 55, 56 and 57. It requires separate control of k equal to one and h equal to three.

## 28   A parametric optimization problem

Fix a width vector a. Retain a fraction 1−α of the mixed cost while leaving the transferred cost unchanged. Define Fₐ(α) as the minimum of the following linear program. A variable Xᵤ counts rows of multiplicity vector u in the intersections of our old colour. Nonnegative rational values are allowed.

    2 ≤ Σ uⱼ ≤ 5 ,      0 ≤ uⱼ ≤ min(5, ⌊5aⱼ/3⌋) .

    minimize  Σᵤ Xᵤ ( ℓ(u) − αR(u) ) ,     0 ≤ α ≤ 1 .

A zero-width coordinate is always zero. Rows of total multiplicity zero or one contribute neither second moments nor price and are initially omitted. The two cost functions are determined by Section 8.

At total five concentrated in one cell both costs vanish. A split at total five has ℓ equal to the sum of the cell factorials and R zero. Otherwise both equal the falling factorial of the total.

## 29   Constraints retained in the relaxation

Retain a product-moment equality for each unordered pair of distinct positive columns. Each column of width at least two also contributes a factorial moment. The remaining diagonal equations are automatic under the type restrictions.

    Σ Xᵤ uⱼuₖ = 20aⱼaₖ ,       Σ Xᵤ φ(uⱼ) = 20φ(aⱼ) .

    Σ Xᵤ uⱼ ≤ 270aⱼ ,       Σ Xᵤ [uⱼ=5] ≤ 3   (aⱼ=3) .

The last cap comes from studies 603 and 604. Fifteen points of a width-three set exactly accommodate five closed triples. From any common position both rows would be forced to select the position three steps along its cycle. This gives a quadrangle, so the rows are disjoint and there are at most three.

Fill the first-moment slack with singleton rows. All first targets sum to 2970 and every retained row uses at least two occurrences. Completion therefore uses at most 2970 rows. Zeros fill the remainder.

## 30   Rational endpoint certificates

Let A collect equalities and U collect upper bounds, with right sides b and d. Each segment records one feasible primal X and a separate feasible dual pair y,z at each end, with all components of z nonpositive.

    Aᵀy + Uᵀz ≤ ℓ − αR ,       bᵀy+dᵀz = (ℓ−αR)ᵀ X .

The first comparison is checked column by column, including types absent from the primal solution. Objective equality establishes optimality of the same X at both ends. Interpolate the two dual solutions linearly. The signs are preserved and the right side varies affinely. The same primal solution is therefore optimal throughout the interval.

The verifier requires contiguous coverage of zero to one, matching endpoint values and a strictly increasing discounted amount across segments. Every listed interior knot thus marks a genuine slope change.

## 31   Finding every breakpoint

Solve at the two ends. Each feasible solution provides a global affine upper bound B−αR. If the same line is optimal at both ends, accept the segment. Otherwise the two endpoint lines cross in the interior. Solve again at the crossing.

If the optimum at the crossing equals the value of both lines, two segments are certified. If it lies below, split the interval at that point and recurse. Floating-point optimization supplies candidate solutions and fractions. A candidate that fails rational validation stops the search.

The run produced 153 intervals over 36 profiles. The main verifier regenerates all variables and constraints from the archived profiles without calling the search routine. It checks each segment independently. Reproduction does not require an optimizer to choose the same basis.

## 32   Optimality of a uniform coefficient

Consider only split profiles of maximum width at most nine. Multiply each optimum by its positive support n, then divide by the positive number 20−10α. The denominator comes from averaging the two directed upper budgets.

    G(α) = minₐ n Fₐ(α)/(20−10α) .

At one quarter, all 35 profiles have nF at least one thousand. Two feasible solutions give a global upper bound on G. One for 0,2,3,3,3 has B equal to 250 and R zero. One for 2,2,2,2,3 has B equal to 240 and R equal to 160.

    G(α) ≤ min(1000 , 1200−800α)/(20−10α) .

The left branch increases strictly and the right branch decreases strictly. They meet at one quarter, giving the unique maximizing parameter and value 400/7.

## 33   Conditioning on the support

Minimizing only over profiles with exactly n positive cells, still excluding width ten, gives the following results. Candidates are interval ends and intersections of affine pieces inside both intervals of validity.

       n   α   Gₙ(α)

       2   0   64

       3   5/12   1440/19

       4   99/136   12832/173

       5   3/14   288/5

Between consecutive candidates the affine piece giving the minimum is fixed. Its quotient with a common positive affine denominator has derivative of constant sign. No search inside an open interval is required.

Do not identify n with the number h of split colours. With h four, a row can have support only two. Its bound at 99/136 needs a separate calculation. Choosing separate discounts by row also changes the global budget.

## 34   Verification and use of the atlas

The main entry points are Q605.sumCriterion, Q605.high and Q605.separated. Unit605.rigidity handles local equality, Quarter605.mainRow treats ordinary rows and Bridge605.aggregate treats the full matrix. Q605.combined adds the earlier restoration theorem.

Formalization starts from Graph and two LocalData records sharing the core. The exact optimization and optimality comparison are checked by a separate program. They supply no assumptions to Lean. Run sh replay.sh and then check.py using Python with assertions enabled.

In the atlas B and R denote total price and old repetitions for a primal solution. Endpoint columns show optimal objective values and the last column counts positive types. Neighbouring segments can have different solutions at their common endpoint.

No graph realization follows from the relaxed solutions. The existence question for degree 57 is left open.

## Profile 01   Widths 0,0,0,1,10

### 8 allowed types and 2 moment equations

       α₀   α₁   B   R   F(α₀)   F(α₁)   #X

       0   1   400   400   400   0   2

At one quarter use segment 1, interpolating the endpoint duals with weights 3/4 and 1/4. Equality multipliers contribute 300 and upper bounds contribute 0. The primal uses 2 of the 2 tight columns.

    F(1/4) = 400 − (400)/4 = 300 ,    4nF = 2400 .

At one sixth, segment 1 gives 1000/3. After normalization by the two directed budgets, the profile values at one sixth and one quarter are 400/11 and 240/7.

Support alone is insufficient here. Use paired colours and column sums as in Sections 19 through 23.

## Profile 02   Widths 0,0,0,2,9

### 15 allowed types and 3 moment equations

       α₀   α₁   B   R   F(α₀)   F(α₁)   #X

       0   1/3   640   480   640   480   3

       1/3   5/9   2080/3   640   480   3040/9   3

       5/9   1   760   760   3040/9   0   3

At one quarter use segment 1, interpolating the endpoint duals with weights 1/4 and 3/4. Equality multipliers contribute 520 and upper bounds contribute 0. The primal uses 3 of the 3 tight columns.

    F(1/4) = 640 − (480)/4 = 520 ,    4nF = 4160 .

At one sixth, segment 1 gives 560. After normalization by the two directed budgets, the profile values at one sixth and one quarter are 672/11 and 416/7.

In units of the scaled quantity nT, this profile has slack 160 above the common target at one quarter.

## Profile 03   Widths 0,0,0,3,8

### 18 allowed types and 3 moment equations

       α₀   α₁   B   R   F(α₀)   F(α₁)   #X

       0   1/3   720   240   720   640   3

       1/3   5/9   920   840   640   1360/3   4

       5/9   1   1020   1020   1360/3   0   4

At one quarter use segment 1, interpolating the endpoint duals with weights 1/4 and 3/4. Equality multipliers contribute 660 and upper bounds contribute 0. The primal uses 3 of the 3 tight columns.

    F(1/4) = 720 − (240)/4 = 660 ,    4nF = 5280 .

At one sixth, segment 1 gives 680. After normalization by the two directed budgets, the profile values at one sixth and one quarter are 816/11 and 528/7.

In units of the scaled quantity nT, this profile has slack 1280 above the common target at one quarter.

## Profile 04   Widths 0,0,0,4,7

### 18 allowed types and 3 moment equations

       α₀   α₁   B   R   F(α₀)   F(α₁)   #X

       0   1/3   2240/3   0   2240/3   2240/3   3

       1/3   1   1120   1120   2240/3   0   3

At one quarter use segment 1, interpolating the endpoint duals with weights 1/4 and 3/4. Equality multipliers contribute 2240/3 and upper bounds contribute 0. The primal uses 3 of the 4 tight columns.

    F(1/4) = 2240/3 − (0)/4 = 2240/3 ,    4nF = 17920/3 .

At one sixth, segment 1 gives 2240/3. After normalization by the two directed budgets, the profile values at one sixth and one quarter are 896/11 and 256/3.

In units of the scaled quantity nT, this profile has slack 5920/3 above the common target at one quarter.

## Profile 05   Widths 0,0,0,5,6

### 18 allowed types and 3 moment equations

       α₀   α₁   B   R   F(α₀)   F(α₁)   #X

       0   1/3   800   0   800   800   2

       1/3   1   1200   1200   800   0   3

At one quarter use segment 1, interpolating the endpoint duals with weights 1/4 and 3/4. Equality multipliers contribute 800 and upper bounds contribute 0. The primal uses 2 of the 4 tight columns.

    F(1/4) = 800 − (0)/4 = 800 ,    4nF = 6400 .

At one sixth, segment 1 gives 800. After normalization by the two directed budgets, the profile values at one sixth and one quarter are 960/11 and 640/7.

In units of the scaled quantity nT, this profile has slack 2400 above the common target at one quarter.

## Profile 06   Widths 0,0,1,1,9

### 16 allowed types and 4 moment equations

       α₀   α₁   B   R   F(α₀)   F(α₁)   #X

       0   4/7   600   480   600   2280/7   4

       4/7   1   760   760   2280/7   0   4

At one quarter use segment 1, interpolating the endpoint duals with weights 9/16 and 7/16. Equality multipliers contribute 480 and upper bounds contribute 0. The primal uses 4 of the 4 tight columns.

    F(1/4) = 600 − (480)/4 = 480 ,    4nF = 5760 .

At one sixth, segment 1 gives 520. After normalization by the two directed budgets, the profile values at one sixth and one quarter are 936/11 and 576/7.

In units of the scaled quantity nT, this profile has slack 1760 above the common target at one quarter.

## Profile 07   Widths 0,0,1,2,8

### 28 allowed types and 5 moment equations

       α₀   α₁   B   R   F(α₀)   F(α₁)   #X

       0   1/3   640   240   640   560   5

       1/3   7/9   800   720   560   240   4

       7/9   1   1080   1080   240   0   5

At one quarter use segment 1, interpolating the endpoint duals with weights 1/4 and 3/4. Equality multipliers contribute 580 and upper bounds contribute 0. The primal uses 5 of the 5 tight columns.

    F(1/4) = 640 − (240)/4 = 580 ,    4nF = 6960 .

At one sixth, segment 1 gives 600. After normalization by the two directed budgets, the profile values at one sixth and one quarter are 1080/11 and 696/7.

In units of the scaled quantity nT, this profile has slack 2960 above the common target at one quarter.

## Profile 08   Widths 0,0,1,3,7

### 32 allowed types and 5 moment equations

       α₀   α₁   B   R   F(α₀)   F(α₁)   #X

       0   1/3   1880/3   0   1880/3   1880/3   5

       1/3   7/9   880   760   1880/3   2600/9   5

       7/9   1   1300   1300   2600/9   0   5

At one quarter use segment 1, interpolating the endpoint duals with weights 1/4 and 3/4. Equality multipliers contribute 1880/3 and upper bounds contribute 0. The primal uses 5 of the 6 tight columns.

    F(1/4) = 1880/3 − (0)/4 = 1880/3 ,    4nF = 7520 .

At one sixth, segment 1 gives 1880/3. After normalization by the two directed budgets, the profile values at one sixth and one quarter are 1128/11 and 752/7.

In units of the scaled quantity nT, this profile has slack 3520 above the common target at one quarter.

## Profile 09   Widths 0,0,1,4,6

### 32 allowed types and 5 moment equations

       α₀   α₁   B   R   F(α₀)   F(α₁)   #X

       0   1/3   640   0   640   640   5

       1/3   3/4   880   720   640   340   5

       3/4   1   1360   1360   340   0   5

At one quarter use segment 1, interpolating the endpoint duals with weights 1/4 and 3/4. Equality multipliers contribute 640 and upper bounds contribute 0. The primal uses 5 of the 6 tight columns.

    F(1/4) = 640 − (0)/4 = 640 ,    4nF = 7680 .

At one sixth, segment 1 gives 640. After normalization by the two directed budgets, the profile values at one sixth and one quarter are 1152/11 and 768/7.

In units of the scaled quantity nT, this profile has slack 3680 above the common target at one quarter.

## Profile 10   Widths 0,0,1,5,5

### 32 allowed types and 5 moment equations

       α₀   α₁   B   R   F(α₀)   F(α₁)   #X

       0   1/3   600   0   600   600   3

       1/3   3/4   800   600   600   350   4

       3/4   1   1400   1400   350   0   4

At one quarter use segment 1, interpolating the endpoint duals with weights 1/4 and 3/4. Equality multipliers contribute 600 and upper bounds contribute 0. The primal uses 3 of the 5 tight columns.

    F(1/4) = 600 − (0)/4 = 600 ,    4nF = 7200 .

At one sixth, segment 1 gives 600. After normalization by the two directed budgets, the profile values at one sixth and one quarter are 1080/11 and 720/7.

In units of the scaled quantity nT, this profile has slack 3200 above the common target at one quarter.

## Profile 11   Widths 0,0,2,2,7

### 44 allowed types and 6 moment equations

       α₀   α₁   B   R   F(α₀)   F(α₁)   #X

       0   1/3   1760/3   0   1760/3   1760/3   4

       1/3   3/4   800   640   1760/3   320   5

       3/4   4/5   1040   960   320   272   4

       4/5   1   1360   1360   272   0   6

At one quarter use segment 1, interpolating the endpoint duals with weights 1/4 and 3/4. Equality multipliers contribute 1760/3 and upper bounds contribute 0. The primal uses 4 of the 8 tight columns.

    F(1/4) = 1760/3 − (0)/4 = 1760/3 ,    4nF = 7040 .

At one sixth, segment 1 gives 1760/3. After normalization by the two directed budgets, the profile values at one sixth and one quarter are 96 and 704/7.

In units of the scaled quantity nT, this profile has slack 3040 above the common target at one quarter.

## Profile 12   Widths 0,0,2,3,6

### 48 allowed types and 6 moment equations

       α₀   α₁   B   R   F(α₀)   F(α₁)   #X

       0   1/3   560   0   560   560   6

       1/3   3/4   720   480   560   360   6

       3/4   7/9   1080   960   360   1000/3   7

       7/9   4/5   1220   1140   1000/3   308   7

       4/5   1   1540   1540   308   0   7

At one quarter use segment 1, interpolating the endpoint duals with weights 1/4 and 3/4. Equality multipliers contribute 560 and upper bounds contribute 0. The primal uses 6 of the 9 tight columns.

    F(1/4) = 560 − (0)/4 = 560 ,    4nF = 6720 .

At one sixth, segment 1 gives 560. After normalization by the two directed budgets, the profile values at one sixth and one quarter are 1008/11 and 96.

In units of the scaled quantity nT, this profile has slack 2720 above the common target at one quarter.

## Profile 13   Widths 0,0,2,4,5

### 48 allowed types and 6 moment equations

       α₀   α₁   B   R   F(α₀)   F(α₁)   #X

       0   1/3   480   0   480   480   5

       1/3   3/4   560   240   480   380   5

       3/4   7/9   1280   1200   380   1040/3   5

       7/9   1   1560   1560   1040/3   0   5

At one quarter use segment 1, interpolating the endpoint duals with weights 1/4 and 3/4. Equality multipliers contribute 480 and upper bounds contribute 0. The primal uses 5 of the 9 tight columns.

    F(1/4) = 480 − (0)/4 = 480 ,    4nF = 5760 .

At one sixth, segment 1 gives 480. After normalization by the two directed budgets, the profile values at one sixth and one quarter are 864/11 and 576/7.

In units of the scaled quantity nT, this profile has slack 1760 above the common target at one quarter.

## Profile 14   Widths 0,0,3,3,5

### 52 allowed types and 6 moment equations

       α₀   α₁   B   R   F(α₀)   F(α₁)   #X

       0   1/3   440   0   440   440   6

       1/3   3/4   480   120   440   390   5

       3/4   4/5   1200   1080   390   336   7

       4/5   1   1680   1680   336   0   8

At one quarter use segment 1, interpolating the endpoint duals with weights 1/4 and 3/4. Equality multipliers contribute 440 and upper bounds contribute 0. The primal uses 6 of the 10 tight columns.

    F(1/4) = 440 − (0)/4 = 440 ,    4nF = 5280 .

At one sixth, segment 1 gives 440. After normalization by the two directed budgets, the profile values at one sixth and one quarter are 72 and 528/7.

In units of the scaled quantity nT, this profile has slack 1280 above the common target at one quarter.

## Profile 15   Widths 0,0,3,4,4

### 52 allowed types and 6 moment equations

       α₀   α₁   B   R   F(α₀)   F(α₁)   #X

       0   3/4   400   0   400   400   6

       3/4   7/9   1240   1120   400   3320/9   7

       7/9   1   1660   1660   3320/9   0   6

At one quarter use segment 1, interpolating the endpoint duals with weights 2/3 and 1/3. Equality multipliers contribute 400 and upper bounds contribute 0. The primal uses 6 of the 6 tight columns.

    F(1/4) = 400 − (0)/4 = 400 ,    4nF = 4800 .

At one sixth, segment 1 gives 400. After normalization by the two directed budgets, the profile values at one sixth and one quarter are 720/11 and 480/7.

In units of the scaled quantity nT, this profile has slack 800 above the common target at one quarter.

## Profile 16   Widths 0,1,1,1,8

### 31 allowed types and 7 moment equations

       α₀   α₁   B   R   F(α₀)   F(α₁)   #X

       0   1/3   600   240   600   520   7

       1/3   8/9   760   720   520   120   5

       8/9   1   1080   1080   120   0   5

At one quarter use segment 1, interpolating the endpoint duals with weights 1/4 and 3/4. Equality multipliers contribute 540 and upper bounds contribute 0. The primal uses 7 of the 7 tight columns.

    F(1/4) = 600 − (240)/4 = 540 ,    4nF = 8640 .

At one sixth, segment 1 gives 560. After normalization by the two directed budgets, the profile values at one sixth and one quarter are 1344/11 and 864/7.

In units of the scaled quantity nT, this profile has slack 4640 above the common target at one quarter.

## Profile 17   Widths 0,1,1,2,7

### 51 allowed types and 8 moment equations

       α₀   α₁   B   R   F(α₀)   F(α₁)   #X

       0   1/3   1640/3   0   1640/3   1640/3   7

       1/3   3/4   760   640   1640/3   280   7

       3/4   9/10   1000   960   280   136   5

       9/10   1   1360   1360   136   0   8

At one quarter use segment 1, interpolating the endpoint duals with weights 1/4 and 3/4. Equality multipliers contribute 1640/3 and upper bounds contribute 0. The primal uses 7 of the 9 tight columns.

    F(1/4) = 1640/3 − (0)/4 = 1640/3 ,    4nF = 26240/3 .

At one sixth, segment 1 gives 1640/3. After normalization by the two directed budgets, the profile values at one sixth and one quarter are 1312/11 and 2624/21.

In units of the scaled quantity nT, this profile has slack 14240/3 above the common target at one quarter.

## Profile 18   Widths 0,1,1,3,6

### 56 allowed types and 8 moment equations

       α₀   α₁   B   R   F(α₀)   F(α₁)   #X

       0   1/3   520   0   520   520   8

       1/3   3/4   680   480   520   320   8

       3/4   7/9   1040   960   320   880/3   8

       7/9   9/10   1180   1140   880/3   154   9

       9/10   1   1540   1540   154   0   9

At one quarter use segment 1, interpolating the endpoint duals with weights 1/4 and 3/4. Equality multipliers contribute 520 and upper bounds contribute 0. The primal uses 8 of the 10 tight columns.

    F(1/4) = 520 − (0)/4 = 520 ,    4nF = 8320 .

At one sixth, segment 1 gives 520. After normalization by the two directed budgets, the profile values at one sixth and one quarter are 1248/11 and 832/7.

In units of the scaled quantity nT, this profile has slack 4320 above the common target at one quarter.

## Profile 19   Widths 0,1,1,4,5

### 56 allowed types and 8 moment equations

       α₀   α₁   B   R   F(α₀)   F(α₁)   #X

       0   1/3   440   0   440   440   5

       1/3   3/4   520   240   440   340   6

       3/4   8/9   1240   1200   340   520/3   6

       8/9   1   1560   1560   520/3   0   8

At one quarter use segment 1, interpolating the endpoint duals with weights 1/4 and 3/4. Equality multipliers contribute 440 and upper bounds contribute 0. The primal uses 5 of the 8 tight columns.

    F(1/4) = 440 − (0)/4 = 440 ,    4nF = 7040 .

At one sixth, segment 1 gives 440. After normalization by the two directed budgets, the profile values at one sixth and one quarter are 96 and 704/7.

In units of the scaled quantity nT, this profile has slack 3040 above the common target at one quarter.

## Profile 20   Widths 0,1,2,2,6

### 76 allowed types and 9 moment equations

       α₀   α₁   B   R   F(α₀)   F(α₁)   #X

       0   1/3   480   0   480   480   9

       1/3   5/9   1840/3   400   480   3520/9   9

       5/9   3/4   680   520   3520/9   290   7

       3/4   4/5   800   680   290   256   8

       4/5   6/7   960   880   256   1440/7   8

       6/7   9/10   1120   3200/3   1440/7   160   9

       9/10   1   1600   1600   160   0   9

At one quarter use segment 1, interpolating the endpoint duals with weights 1/4 and 3/4. Equality multipliers contribute 480 and upper bounds contribute 0. The primal uses 9 of the 13 tight columns.

    F(1/4) = 480 − (0)/4 = 480 ,    4nF = 7680 .

At one sixth, segment 1 gives 480. After normalization by the two directed budgets, the profile values at one sixth and one quarter are 1152/11 and 768/7.

In units of the scaled quantity nT, this profile has slack 3680 above the common target at one quarter.

## Profile 21   Widths 0,1,2,3,5

### 81 allowed types and 9 moment equations

       α₀   α₁   B   R   F(α₀)   F(α₁)   #X

       0   1/3   360   0   360   360   6

       1/3   3/4   400   120   360   310   7

       3/4   7/9   760   600   310   880/3   9

       7/9   4/5   900   780   880/3   276   10

       4/5   6/7   1060   980   276   220   10

       6/7   9/10   1140   3220/3   220   174   10

       9/10   1   1740   1740   174   0   8

At one quarter use segment 1, interpolating the endpoint duals with weights 1/4 and 3/4. Equality multipliers contribute 360 and upper bounds contribute 0. The primal uses 6 of the 11 tight columns.

    F(1/4) = 360 − (0)/4 = 360 ,    4nF = 5760 .

At one sixth, segment 1 gives 360. After normalization by the two directed budgets, the profile values at one sixth and one quarter are 864/11 and 576/7.

In units of the scaled quantity nT, this profile has slack 1760 above the common target at one quarter.

## Profile 22   Widths 0,1,2,4,4

### 81 allowed types and 9 moment equations

       α₀   α₁   B   R   F(α₀)   F(α₁)   #X

       0   2/7   2440/7   0   2440/7   2440/7   8

       2/7   2/3   360   40   2440/7   1000/3   7

       2/3   3/4   440   160   1000/3   320   9

       3/4   7/9   800   640   320   2720/9   9

       7/9   7/8   1080   1000   2720/9   205   8

       7/8   9/10   1360   1320   205   172   6

       9/10   1   1720   1720   172   0   7

At one quarter use segment 1, interpolating the endpoint duals with weights 1/8 and 7/8. Equality multipliers contribute 2440/7 and upper bounds contribute 0. The primal uses 8 of the 10 tight columns.

    F(1/4) = 2440/7 − (0)/4 = 2440/7 ,    4nF = 39040/7 .

At one sixth, segment 1 gives 2440/7. After normalization by the two directed budgets, the profile values at one sixth and one quarter are 5856/77 and 3904/49.

In units of the scaled quantity nT, this profile has slack 11040/7 above the common target at one quarter.

## Profile 23   Widths 0,1,3,3,4

### 86 allowed types and 9 moment equations

       α₀   α₁   B   R   F(α₀)   F(α₁)   #X

       0   3/4   305   0   305   305   9

       3/4   4/5   680   500   305   280   10

       4/5   6/7   1000   900   280   1600/7   10

       6/7   9/10   1120   1040   1600/7   184   11

       9/10   1   1840   1840   184   0   7

At one quarter use segment 1, interpolating the endpoint duals with weights 2/3 and 1/3. Equality multipliers contribute 305 and upper bounds contribute 0. The primal uses 9 of the 9 tight columns.

    F(1/4) = 305 − (0)/4 = 305 ,    4nF = 4880 .

At one sixth, segment 1 gives 305. After normalization by the two directed budgets, the profile values at one sixth and one quarter are 732/11 and 488/7.

In units of the scaled quantity nT, this profile has slack 880 above the common target at one quarter.

## Profile 24   Widths 0,2,2,2,5

### 106 allowed types and 10 moment equations

       α₀   α₁   B   R   F(α₀)   F(α₁)   #X

       0   5/9   320   0   320   320   5

       5/9   13/15   520   360   320   208   7

       13/15   9/10   936   840   208   180   10

       9/10   1   1800   1800   180   0   9

At one quarter use segment 1, interpolating the endpoint duals with weights 11/20 and 9/20. Equality multipliers contribute 320 and upper bounds contribute 0. The primal uses 5 of the 11 tight columns.

    F(1/4) = 320 − (0)/4 = 320 ,    4nF = 5120 .

At one sixth, segment 1 gives 320. After normalization by the two directed budgets, the profile values at one sixth and one quarter are 768/11 and 512/7.

In units of the scaled quantity nT, this profile has slack 1120 above the common target at one quarter.

## Profile 25   Widths 0,2,2,3,4

### 111 allowed types and 10 moment equations

       α₀   α₁   B   R   F(α₀)   F(α₁)   #X

       0   2/7   2080/7   0   2080/7   2080/7   9

       2/7   2/3   320   80   2080/7   800/3   8

       2/3   3/4   360   140   800/3   255   11

       3/4   7/9   420   220   255   2240/9   11

       7/9   7/8   560   400   2240/9   210   9

       7/8   9/10   910   800   210   190   11

       9/10   1   1900   1900   190   0   10

At one quarter use segment 1, interpolating the endpoint duals with weights 1/8 and 7/8. Equality multipliers contribute 2080/7 and upper bounds contribute 0. The primal uses 9 of the 14 tight columns.

    F(1/4) = 2080/7 − (0)/4 = 2080/7 ,    4nF = 33280/7 .

At one sixth, segment 1 gives 2080/7. After normalization by the two directed budgets, the profile values at one sixth and one quarter are 4992/77 and 3328/49.

In units of the scaled quantity nT, this profile has slack 5280/7 above the common target at one quarter.

## Profile 26   Widths 0,2,3,3,3

### 116 allowed types and 10 moment equations

       α₀   α₁   B   R   F(α₀)   F(α₁)   #X

       0   3/8   250   0   250   250   10

       3/8   3/4   265   40   250   235   10

       3/4   9/10   400   220   235   202   8

       9/10   1   2020   2020   202   0   13

At one quarter use segment 1, interpolating the endpoint duals with weights 1/3 and 2/3. Equality multipliers contribute 250 and upper bounds contribute 0. The primal uses 10 of the 10 tight columns.

    F(1/4) = 250 − (0)/4 = 250 ,    4nF = 4000 .

At one sixth, segment 1 gives 250. After normalization by the two directed budgets, the profile values at one sixth and one quarter are 600/11 and 400/7.

This profile is tight at the uniform optimum and supplies one of the two controlling lines in Section 32.

## Profile 27   Widths 1,1,1,1,7

### 58 allowed types and 11 moment equations

       α₀   α₁   B   R   F(α₀)   F(α₁)   #X

       0   1/3   1520/3   0   1520/3   1520/3   11

       1/3   3/4   720   640   1520/3   240   9

       3/4   1   960   960   240   0   6

At one quarter use segment 1, interpolating the endpoint duals with weights 1/4 and 3/4. Equality multipliers contribute 1520/3 and upper bounds contribute 0. The primal uses 11 of the 11 tight columns.

    F(1/4) = 1520/3 − (0)/4 = 1520/3 ,    4nF = 30400/3 .

At one sixth, segment 1 gives 1520/3. After normalization by the two directed budgets, the profile values at one sixth and one quarter are 1520/11 and 3040/21.

In units of the scaled quantity nT, this profile has slack 18400/3 above the common target at one quarter.

## Profile 28   Widths 1,1,1,2,6

### 90 allowed types and 12 moment equations

       α₀   α₁   B   R   F(α₀)   F(α₁)   #X

       0   1/3   440   0   440   440   10

       1/3   5/9   1720/3   400   440   3160/9   9

       5/9   25/31   640   520   3160/9   6840/31   9

       25/31   17/20   2920/3   2800/3   6840/31   180   9

       17/20   1   1200   1200   180   0   10

At one quarter use segment 1, interpolating the endpoint duals with weights 1/4 and 3/4. Equality multipliers contribute 440 and upper bounds contribute 0. The primal uses 10 of the 16 tight columns.

    F(1/4) = 440 − (0)/4 = 440 ,    4nF = 8800 .

At one sixth, segment 1 gives 440. After normalization by the two directed budgets, the profile values at one sixth and one quarter are 120 and 880/7.

In units of the scaled quantity nT, this profile has slack 4800 above the common target at one quarter.

## Profile 29   Widths 1,1,1,3,5

### 96 allowed types and 12 moment equations

       α₀   α₁   B   R   F(α₀)   F(α₁)   #X

       0   1/3   320   0   320   320   8

       1/3   3/4   360   120   320   270   9

       3/4   14/17   720   600   270   3840/17   12

       14/17   17/20   1000   940   3840/17   201   13

       17/20   1   1340   1340   201   0   11

At one quarter use segment 1, interpolating the endpoint duals with weights 1/4 and 3/4. Equality multipliers contribute 320 and upper bounds contribute 0. The primal uses 8 of the 14 tight columns.

    F(1/4) = 320 − (0)/4 = 320 ,    4nF = 6400 .

At one sixth, segment 1 gives 320. After normalization by the two directed budgets, the profile values at one sixth and one quarter are 960/11 and 640/7.

In units of the scaled quantity nT, this profile has slack 2400 above the common target at one quarter.

## Profile 30   Widths 1,1,1,4,4

### 96 allowed types and 12 moment equations

       α₀   α₁   B   R   F(α₀)   F(α₁)   #X

       0   4/7   2160/7   0   2160/7   2160/7   12

       4/7   3/4   400   160   2160/7   280   12

       3/4   14/17   760   640   280   3960/17   12

       14/17   1   1320   1320   3960/17   0   7

At one quarter use segment 1, interpolating the endpoint duals with weights 9/16 and 7/16. Equality multipliers contribute 2160/7 and upper bounds contribute 0. The primal uses 12 of the 12 tight columns.

    F(1/4) = 2160/7 − (0)/4 = 2160/7 ,    4nF = 43200/7 .

At one sixth, segment 1 gives 2160/7. After normalization by the two directed budgets, the profile values at one sixth and one quarter are 6480/77 and 4320/49.

In units of the scaled quantity nT, this profile has slack 15200/7 above the common target at one quarter.

## Profile 31   Widths 1,1,2,2,5

### 128 allowed types and 13 moment equations

       α₀   α₁   B   R   F(α₀)   F(α₁)   #X

       0   5/9   280   0   280   280   9

       5/9   3/4   380   180   280   245   10

       3/4   4/5   680   580   245   216   11

       4/5   6/7   760   680   216   1240/7   11

       6/7   9/10   920   2600/3   1240/7   140   13

       9/10   1   1400   1400   140   0   13

At one quarter use segment 1, interpolating the endpoint duals with weights 11/20 and 9/20. Equality multipliers contribute 280 and upper bounds contribute 0. The primal uses 9 of the 16 tight columns.

    F(1/4) = 280 − (0)/4 = 280 ,    4nF = 5600 .

At one sixth, segment 1 gives 280. After normalization by the two directed budgets, the profile values at one sixth and one quarter are 840/11 and 80.

In units of the scaled quantity nT, this profile has slack 1600 above the common target at one quarter.

## Profile 32   Widths 1,1,2,3,4

### 134 allowed types and 13 moment equations

       α₀   α₁   B   R   F(α₀)   F(α₁)   #X

       0   2/7   1800/7   0   1800/7   1800/7   13

       2/7   4/7   1880/7   40   1800/7   1720/7   13

       4/7   2/3   280   60   1720/7   240   12

       2/3   3/4   300   90   240   465/2   13

       3/4   4/5   420   250   465/2   220   13

       4/5   14/17   660   550   220   3520/17   14

       14/17   7/8   800   720   3520/17   170   13

       7/8   9/10   870   800   170   150   13

       9/10   1   1500   1500   150   0   12

At one quarter use segment 1, interpolating the endpoint duals with weights 1/8 and 7/8. Equality multipliers contribute 1800/7 and upper bounds contribute 0. The primal uses 13 of the 17 tight columns.

    F(1/4) = 1800/7 − (0)/4 = 1800/7 ,    4nF = 36000/7 .

At one sixth, segment 1 gives 1800/7. After normalization by the two directed budgets, the profile values at one sixth and one quarter are 5400/77 and 3600/49.

In units of the scaled quantity nT, this profile has slack 8000/7 above the common target at one quarter.

## Profile 33   Widths 1,1,3,3,3

### 140 allowed types and 13 moment equations

       α₀   α₁   B   R   F(α₀)   F(α₁)   #X

       0   3/4   210   0   210   210   13

       3/4   4/5   300   120   210   204   14

       4/5   9/10   540   420   204   162   14

       9/10   1   1620   1620   162   0   12

At one quarter use segment 1, interpolating the endpoint duals with weights 2/3 and 1/3. Equality multipliers contribute 210 and upper bounds contribute 0. The primal uses 13 of the 13 tight columns.

    F(1/4) = 210 − (0)/4 = 210 ,    4nF = 4200 .

At one sixth, segment 1 gives 210. After normalization by the two directed budgets, the profile values at one sixth and one quarter are 630/11 and 60.

In units of the scaled quantity nT, this profile has slack 200 above the common target at one quarter.

## Profile 34   Widths 1,2,2,2,4

### 172 allowed types and 14 moment equations

       α₀   α₁   B   R   F(α₀)   F(α₁)   #X

       0   1/6   260   0   260   260   13

       1/6   3/4   280   120   260   190   9

       3/4   13/15   520   440   190   416/3   9

       13/15   9/10   728   680   416/3   116   12

       9/10   1   1160   1160   116   0   10

At one quarter use segment 2, interpolating the endpoint duals with weights 6/7 and 1/7. Equality multipliers contribute 250 and upper bounds contribute 0. The primal uses 9 of the 12 tight columns.

    F(1/4) = 280 − (120)/4 = 250 ,    4nF = 5000 .

At one sixth, segment 2 gives 260. After normalization by the two directed budgets, the profile values at one sixth and one quarter are 780/11 and 500/7.

In units of the scaled quantity nT, this profile has slack 1000 above the common target at one quarter.

## Profile 35   Widths 1,2,2,3,3

### 178 allowed types and 14 moment equations

       α₀   α₁   B   R   F(α₀)   F(α₁)   #X

       0   2/7   1440/7   0   1440/7   1440/7   13

       2/7   4/7   1600/7   80   1440/7   1280/7   14

       4/7   14/17   240   100   1280/7   2680/17   12

       14/17   17/20   1000/3   640/3   2680/17   152   15

       17/20   9/10   560   480   152   128   12

       9/10   1   1280   1280   128   0   15

At one quarter use segment 1, interpolating the endpoint duals with weights 1/8 and 7/8. Equality multipliers contribute 1440/7 and upper bounds contribute 0. The primal uses 13 of the 22 tight columns.

    F(1/4) = 1440/7 − (0)/4 = 1440/7 ,    4nF = 28800/7 .

At one sixth, segment 1 gives 1440/7. After normalization by the two directed budgets, the profile values at one sixth and one quarter are 4320/77 and 2880/49.

In units of the scaled quantity nT, this profile has slack 800/7 above the common target at one quarter.

## Profile 36   Widths 2,2,2,2,3

### 222 allowed types and 15 moment equations

       α₀   α₁   B   R   F(α₀)   F(α₁)   #X

       0   1/6   220   40   220   640/3   16

       1/6   3/4   240   160   640/3   120   10

       3/4   4/5   300   240   120   108   14

       4/5   1   540   540   108   0   11

At one quarter use segment 2, interpolating the endpoint duals with weights 6/7 and 1/7. Equality multipliers contribute 200 and upper bounds contribute 0. The primal uses 10 of the 14 tight columns.

    F(1/4) = 240 − (160)/4 = 200 ,    4nF = 4000 .

At one sixth, segment 2 gives 640/3. After normalization by the two directed budgets, the profile values at one sixth and one quarter are 640/11 and 400/7.

This profile is tight at the uniform optimum and supplies one of the two controlling lines in Section 32.
