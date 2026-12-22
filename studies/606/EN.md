# 606　Shared repetitions in colour intersections

Zijia Zhang　·　2026-12-23　·　Working paper, not peer reviewed. Directed by the author with research, proof and writing assistance from ChatGPT.

### A separation of seventy-four at a fixed pentagon

In a hypothetical Moore graph of degree 57 and diameter two, consider two balanced colourings of the five external neighbourhoods of a fixed pentagon. Adjacent rim vertices must agree in colour. Each colouring has at most 550 monochromatic far vertices.

> **Inequivalent colourings have total monochromatic count at most 1026. If each count reaches 514, a unique permutation matches both the rim classes and their monochromatic blocks.**

The proof uses the invariance of repeated pairs in a cell under interchange of the two assignments. Charging and crediting the same quantity in the two directions rules out extremal distributions admitted by one-sided estimates.

The main bound has an independent Lean proof. A supplement of 180 rational optimality certificates restricts inequivalent candidates with totals from 1024 to 1026 to a single matrix of order two after intact colours are removed.

## 01   Which side owns a repetition

Take the five rim neighbours of a far vertex. If two of them are selected by old colour i and by new colour j, their ordered pairs are repetitions under both assignments. The intersection of the two colours identifies this shared contribution.

Study 605 applied a uniform discount to old mixed costs and proved a combined deficit of at least 58 under inequivalence. Two profiles controlled the best discount. Yet assigning all repetitions of a small cell to old mixed rows restricts where those very repetitions can go in the reverse direction.

We express this restriction as an inequality. Weights depend only on cell width and must agree before and after transposition. This permits comparison cell by cell and summation over the full matrix.

## 02   The graph and its colours

Let G be a simple undirected graph on 3250 vertices with adjacency matrix A. Assume degree 57 at every vertex and the following identity with J all ones. These hypotheses exclude triangles and quadrangles and give exactly one common neighbour for each pair of distinct nonadjacent vertices.

    A² + A = 56 I + J .

Fix a pentagon C. Let R comprise its external neighbours and F the remaining vertices outside the cycle. Each cycle vertex has 55 neighbours in R forming one group. A far vertex has one neighbour per group. Each rim vertex has two neighbours in R and 54 in F.

    |C| = 5 ,     |R| = 275 ,     |F| = 2970 .

For equal core indicators the rim indicator is uniquely given by AC−2C. We may therefore add the two counts pointwise.

## 03   Blocks, mixed rows and deficits

In each group use eleven points of each of five colours. Colours are constant along internal rim edges, so each class Wᵢ is a union of rim components. A far vertex x is represented by its five rim neighbours. Put it in Pᵢ when all five belong to Wᵢ. The remaining nonmonochromatic rows form Q.

    B = ⋃ᵢ Pᵢ ,   M = |B| ,   δᵢ = 110−|Pᵢ| ,   D = Σ δᵢ = 550−M .

Use primes for the second assignment. Equivalence means there is a permutation matching both Wᵢ and Pᵢ for every i. Matching the classes suffices to match the blocks, since the two tests use the same five neighbours.

We also use sets as indicators. Local costs are extended by zero outside F, allowing sums over the entire graph.

## 04   Widths and common row types

A cell Uᵢⱼ is the intersection of Wᵢ and W′ⱼ. It is still closed along the rim edges. Every closed set has the same number of points in each group. Let d be the five group counts, N their sum and H the pentagon adjacency operator.

    (3I+H)d = N 1 .

Evaluate A²U on the core to obtain this identity. Subtract the constant solution N/5. Three times the largest absolute deviation is at most twice that deviation, hence it vanishes. Write aᵢⱼ for the common group size. The row and column sums of the resulting matrix are eleven.

At a far vertex let uᵢⱼ count neighbours in Uᵢⱼ. Its row and column sums are the multiplicities under the two assignments, and the total is five. Reversing the comparison transposes this very table.

## 05   Geometry behind the moments

For a closed set U of width a write t for its far multiplicities. The first moment counts 54 outward edges from each rim point. Obtain the second by subtracting the core and rim contributions from the inner product of U with A²U.

    φ(t) = t(t−1) ,     Σ t = 270a ,     Σ φ(t) = 20a(a−1) .

Fix one old colour, suppress its index and write r for its multiplicity and uⱼ for the cell counts. Cells in that row are disjoint. Apply the formula to their union and subtract the separate formulas to obtain product moments.

    Σₓ uⱼuₖ = 20aⱼaₖ   (j ≠ k) ,     Σₓ φ(r) = 2200 .

Each row monochromatic in the old colour takes twenty ordered pairs. The block has size at most 110 and the remaining repetitions sum to 20δᵢ. All deficits are nonnegative integers.

## 06   Why widths two and three differ

Each neighbour of x selected in a closed set brings along its two rim neighbours. These triples are disjoint. If two met, their centres would be adjacent or share a rim neighbour, giving a triangle or quadrangle through x.

    3uⱼ ≤ 5aⱼ .

Thus width one has multiplicity at most one and width two at most three. When a width-three cell is used five times, the triples cover all fifteen points. On each participating cycle the centres must occur every third step.

Two such full rows sharing a centre would also share the next centre three steps along its cycle. Rim cycles have length at least five, so the centres are distinct. This contradicts the absence of quadrangles. At most three rows can fully occupy the same width-three cell.

## 07   Cross pairs and residual repetitions

Write p for the block indicator of the old colour and p′ⱼ for the jth new block indicator. When both select a row, uⱼ equals five. The resulting wⱼ below is nonnegative and has the same value in both directions.

    wⱼ = φ(uⱼ)−20pp′ⱼ ,    e = Σⱼ wⱼ ,     vⱼ = uⱼ(r−uⱼ) ,    c = Σⱼ vⱼ .

The count c records ordered pairs of a common old colour with different new colours. Every cross pair starting in a fixed cell has a reverse pair ending in that cell. Thus twice vⱼ is at most c.

    b(a) = a(11−a) ,    s = Σ b(aⱼ) ,    Σₓ vⱼ = 20b(aⱼ) ,    Σₓ c = 20s .

A width-two cell contributes forty to the sum of w. Width three contributes 120 less twenty times the number of full rows, hence between sixty and 120.

## 08   The original directed budget

Let Rᵢ count repetitions of old colour i on mixed rows, equal to φ(r) below five and zero at five. Define R′ⱼ analogously. The directed price of study 604 leaves each old mixed repetition with its colour and assigns new repetitions inside an old block to the owner of that block.

    ℓᵢ = Rᵢ + p Σⱼ R′ⱼ ,     Σᵢ Σₓ ℓᵢ ≤ 20(D+D′) .

Disjointness of old blocks ensures each new repetition is counted at most once. Without full occupancy by the old colour we have c+e equal to ℓ. With full occupancy and a new split, c+e equals twenty and ℓ equals e. When both assignments are monochromatic in their respective colours, all these quantities vanish.

The direction determines who receives each repetition. We now alter the allocation between directions while keeping the combined budget.

## 09   The transfer identity

Choose a nonnegative function y of widths zero through eleven and use the same function in both directions. The adjusted forward price of a colour on one far row is

    qᵢ = ℓᵢ + Σⱼ (2p−1)y(aᵢⱼ) wᵢⱼ .

In the reverse formula the new colour j takes the lead. For a fixed intersection the two adjustments add to

    2(p+p′ⱼ−1)y(aᵢⱼ) wᵢⱼ ≤ 0 .

If both indicators vanish, the adjustment is nonpositive. If exactly one is one, the adjustments cancel. If both are one all five positions lie in the cell and w vanishes. This last case explains why subtracting twenty on a common monochromatic row was essential.

Write Tᵢ for the sum of qᵢ over the far domain. We have proved

    Σᵢ Tᵢ + Σⱼ T′ⱼ ≤ 40(D+D′) .

An individual qᵢ can be negative. We will discard rows only after justifying nonnegativity.

## 10   Two basic schedules

Schedule A assigns one to every width. It removes internal repetitions on old mixed rows, leaving just cross pairs. On old monochromatic rows it doubles the new repetitions. Schedule B changes two entries.

       y   a=2   a=3   a≠2,3

       A   1   1   1

       B   1/4   7/5   1

Write L for the sum of w over width-two cells in the current row and H for its width-three counterpart. The prices are then explicit.

       p   qᴬ   qᴮ

       0   c   c+3L/4−2H/5

       1   2e   2e−3L/4+2H/5

Schedule B can depress old mixed rows rich in width-three repetitions. We isolate the predictable parts of L and H before summing.

Lean scales q and T by twenty, using integers 20, 5 and 28. The paper reports unscaled values for comparison.

## 11   Removing intact matches

Call a row intact when it contains an eleven and split otherwise. Remove each intact row together with its column, since all other entries of both vanish. With h split rows the residual square matrix has order h, and its transpose also has h split rows.

    n = #{j : aⱼ>0} ,       2 ≤ n ≤ h ≤ 5 .

For an intact row the A price vanishes because all its positions share a cell. Schedule B agrees at widths zero and eleven. The code only needs nonnegativity. The column sums prevent two width-ten cells in a common column.

When h is zero the assignments are equivalent. Otherwise at least two rows split. We distinguish h equal to five from h at most four and show that the two directed costs force combined deficit at least seventy-four.

## 12   One cell under schedule A

Fix column j. If the old colour does not fill the row, twice vⱼ is at most c and the A price equals c. When the old colour fills the row and the new colours split, the integer product t(5−t) for t=uⱼ is at most six. Now c+e equals twenty and the A price equals 2e. Thus at every vertex

    10vⱼ ≤ 3c + 2qᴬ .

On the split monochromatic branch the right side equals 60+e. Both sides vanish on a common monochromatic row. Choosing width m and summing gives

    Tᴬ ≥ 100 b(m) − 30s .

For m ten the remaining width is one and s is twenty, giving at least 400. For m nine the remaining widths are a two or two ones, giving 720 or 660. Their support sizes differ, which matters when summing over colours.

## 13   Profiles with maxima five to nine

For nonzero width x use b(x) at most 6x+6. The difference is (x−2)(x−3), nonnegative on integers. Keep the maximum cell exact and use nonnegativity of all factorials to obtain

    s ≤ min(60+6n+b(m)−6m , 110−m(m−1)) .

Substitute in Section 12. Each entry bounds Tᴬ for one row. We only need supports at most four here.

       m / n   2   3   4

       5   —   660   480

       6   1020   840   660

       7   1060   880   760

       8   960   780   780

       9   720   660   —

Every entry is at least 400. Support two gives at least 720, rising to 960 without a nine. For supports at most three we keep the weaker common constant 550. The later exclusions use only the margins they require.

## 14   Pooling the large cells

Let K consist of columns of width at least three, with size k. Write V for the sum of the corresponding vⱼ and Y for the sum of b(aⱼ) there. Let z be the left side below. When the old colour fills the row we have

    z = 5V − kc ≤ (5+k)e − 5L .

If new colours split, use t(5−t) at most φ(t)+4 in each column of K. Outside K only width-two cells can contribute w, totalling L. Combine V at most e−L+4k with c equal to 20−e. If new colours are monochromatic too, every term is zero.

Otherwise V is at most c, giving z at most (5−k)c. With just one large cell, twice V is at most c, improving this to 3c/2.

    Σₓ z = 20g ,             g = 5Y − ks .

## 15   Small maxima under schedule A

Suppose support and maximum width are both at most four. Since the line sum is eleven, two or three cells have width three or four. Section 14 gives z at most 3c on the old mixed branch and at most 8e on the old monochromatic branch. Hence z never exceeds four times qᴬ.

    Tᴬ ≥ 5g .

       a   n   k   Y   s   Tᴬ ≥

       0,0,3,4,4   3   3   80   80   800

       0,1,2,4,4   4   2   56   84   560

       0,1,3,3,4   4   3   76   86   610

       0,2,2,3,4   4   2   52   88   420

       0,2,3,3,3   4   3   72   90   450

Enumerate d fours and k−d threes. There are 11−n−2k−d twos and 2n+k+d−11 ones. Nonnegativity of all four counts gives precisely the displayed list.

Thus when at least one colour is intact every split row pays at least four hundred under A.

## 16   When all five colours split

When all five colours split, widths 2,2,2,2,3 make schedule A too weak. An old mixed row with just two occurrences of this old colour, both in one width-two cell, has c zero and pays nothing under A. Yet if the reverse row is also mixed, that repetition uses budget in both assignments.

Switch to B and extract two terms whose global contributions can be estimated in advance. Write t and d for the numbers of twos and threes. Define

    f = qᴮ − 3L/4 + 2H/5 ,       U = Σₓ f .

    Tᴮ ≥ U + 30t − 48d .

On old mixed rows f is exactly c. On old monochromatic rows it is 2e−3L/2+4H/5. The global estimate uses L summing to exactly 40t and H to at most 120d. The coefficient on H is negative, which determines the direction of the bound.

## 17   General large-cell bounds

A sum of eleven with at most five entries forces k in the range one to three. On an old monochromatic row f is at least 2e−3L/2, with L at most e. Combine this with Section 14 and check the mixed branch to get the table.

       k   z ≤   20g ≤

       1   3f   3U

       2   4f   4U

       3   4f+L   4U+40t

For k two on the old monochromatic branch, z is at most 7e−5L while 4f is at least 8e−6L. The difference is at least e−L. On the mixed branch z is at most 3c and f equals c.

At k three, dropping L would leave a gap between 8e−5L and 8e−6L. Its sum is 40t.

## 18   Maximum width exactly three

Now e equals L+H because width one cannot repeat. On an old monochromatic row f simplifies to 14e/5−23L/10. Charging the larger cells more strongly lets us improve the pooled bounds.

       k   z ≤   20g ≤

       1   15f/7   15U/7

       2   3f+L/2   3U+20t

       3   3f+3L/2   3U+60t

The first right side becomes 6e−69L/14, slightly above 6e−5L. The second exceeds 7e−5L by 7(e−L)/5. The third exceeds 8e−5L by 2(e−L)/5. All remainders are nonnegative.

On old mixed rows use 3c/2 for k one and the bounds 3c and 2c for k two and three. These comparisons need no count of fully occupied rows.

## 19   Four narrow profiles

With maximum three, d equals k and Y is 24k. The number t of twos equals 11−n−2k and lies between zero and n−k. Check the four possible combinations with Section 18.

       a   k   t   s   g   Tᴮ ≥

       0,2,3,3,3   3   1   90   90   466

       1,1,3,3,3   3   0   92   84   416

       1,2,2,3,3   2   2   94   52   892/3

       2,2,2,2,3   1   4   96   24   296

The first line has support four and the other three have support five. On the last line, 20g equals 480, so U is at least 224. The four twos add back 120 and the three costs at most 48, giving 296.

No overlap in a width-three cell is presumed. Each known common full row would lower the upper bound on the sum of H by another twenty.

## 20   Arithmetic for maxima four to nine

Select a largest cell of width m. All other large cells have widths from three through seven and each contributes at least 24 to Y. The number d of threes is at most k−1. Summing the widths and quadratics of the small cells gives

    Y ≥ b(m)+24(k−1) ,      s = Y + 10(n−k)+8t .

    0 ≤ t ≤ n−k ,     n+2k+t+(m−3) ≤ 11 .

On substituting s in g, the coefficient of Y is 5−k, always positive. Replacing Y by its lower bound is therefore valid. Insert the bound for U from Section 17 in

    Tᴮ ≥ U + 30t − 48(k−1) .

Only six times three branches on m and k remain. Within each branch the inequalities are linear in n and t. The next section gives minima for a hand check.

## 21   A bound for every split profile

Enumerate the integers allowed in Section 20 with k at most three, n from two through five and t from zero through n−k. The entries are guaranteed minima, rounded down. These inequalities may admit more combinations than actual profiles.

       m / k   1   2   3

       4   410   382   514

       5   486   462   684

       6   510   562   —

       7   480   632   —

       8   440   672   —

       9   346   —   —

A ten is accompanied by a single one. Schedule B agrees with A at both widths, giving at least 400 by Section 12. Together with Section 19 this gives at least 296 under B for every split row.

When h is five there are five rows in each direction and their joint sum is at least 2960. Division by forty gives combined deficit at least seventy-four.

## 22   Exceptions with an intact colour

Assume there is an intact colour and at least one split. Seeking a contradiction, suppose D+D′ is at most seventy-three, so M+M′ is at least 1027. By the width-ten theorem of study 605 two tens cannot coexist.

Here is the argument. A ten has two remainders of five rim vertices each. Either remainder can occur at most once on a far row. Write u for the intersection multiplicity, r,r′ for the two colour multiplicities and I for the indicator of their block difference.

    2u(r−u) + 2u(r′−u) + 4I ≤ Rᵢ + R′ⱼ .

When just one of the specified blocks is occupied, the other multiplicity and u are four, giving equality. Otherwise use factorial addition or common occupancy. Both products sum to two hundred. Each ten costs at least forty in paired deficits, and distinct tens use distinct rows and columns.

## 23   Reduction to order two

For h four each of four split rows in each direction pays at least 400 under A. Thus combined deficit is at least eighty. For h three, at most one row contains a ten and it pays at least 400. Each of the other two pays at least 550. Every direction pays at least 1500, giving combined deficit at least seventy-five.

       h   Σ Tᴬ ≥   Σ T′ᴬ ≥   D+D′ ≥

       4   1600   1600   80

       3   1500   1500   75

       2   1440   1440   72

This leaves h two. The residual matrix has line sums eleven, giving entries a,11−a,11−a,a. One ten forces another, already excluded. With maximum width at most eight all four directed rows pay at least 960, a contradiction.

Only widths nine and two remain. Schedule A gives precisely seventy-two as its lower bound here. We need a stronger estimate.

## 24   A correction at order two

On a row with widths nine and two let u denote the multiplicity in the nine and v that in the two. Here L equals φ(v) since a two never fills the row. H vanishes and c equals 2uv. Consider a convex combination of the two schedules.

    qᶜ = (5qᴬ+4qᴮ)/9 .

On an old mixed row it equals c+L/3. On an old monochromatic row it is 2e−L/3. Common occupancy must use the nine and has c,e,L all zero. On a new split v can only be one, two or three.

       v   u   c   e   L   3qᶜ   3c+L

       1   4   8   12   0   72   24

       2   3   12   8   2   46   38

       3   2   12   8   6   42   42

Consequently qᶜ is at least c+L/3 throughout. The last line limits the coefficient. Testing only the first two would allow an excessive correction.

## 25   Separation by seventy-four

For widths nine and two, s equals thirty-six and c sums to 720. The sum of L is forty. In each direction two rows therefore pay at least 2200/3 each. Using the convex combination on both sides preserves the budget of forty times the combined deficit.

    40(D+D′) ≥ 4·2200/3 ,       D+D′ ≥ ⌈220/3⌉ = 74 .

This contradicts the hypothesis of Section 22. The case of five split colours already gave the same lower bound. The theorem thus covers all inequivalent assignments.

> **If M+M′ reaches 1027, the matrix consists of five elevens and twenty zeros. The elevens determine the unique permutation matching the classes, blocks and mixed sets.**

Agreement forces equal counts. No odd total of 1027 or more is possible. A single observed count of 514 does not by this argument imply restoration to 550.

## 26   Thresholds and families

Given the first count, the table lists bounds for an inequivalent partner. The first three columns use the new total and the earlier weighted tests. The final column also incorporates the discrete restriction of study 603 under a saturated reference.

       M   605   1026−M   combined

       513   527   513   513

       514   527   512   512

       520   522   506   506

       525   516   501   501

       530   510   496   496

       535   503   491   491

       550   483   476   450

Three pairwise inequivalent assignments have total count at most 1539 by addition over pairs. At equality all three pair totals must be 1026. The three linear equations then have the unique solution consisting of three counts of 513.

This is one consequence for families of equivalence classes. It leaves attainment of 513 undecided.

## 27   Purpose of the supplementary computation

The proof above used only graph moments, supports and finitely many pointwise estimates. We now fix each schedule and minimize the directed cost in a relaxation for every width profile. This locates where the analytic bounds lose the most and tests which profiles can survive near 1026.

Sort the widths in nondecreasing order, allowing zeros. There are 36 split profiles. For each use the five schedules below. A and B were defined earlier. C assigns two thirds to width two and one elsewhere. It agrees with the convex combination of Section 24 on the exceptional binary profile.

       y   2   3   other

       A   1   1   1

       B   1/4   7/5   1

       C   2/3   1   1

       D   1/3   2   1

       E   29/66   2   1

In the schedule table D names a weight choice. In deficit formulas D retains its original meaning.

## 28   The exact row relaxation

Let u record multiplicities of the old colour in its five cells. Keep integer vectors of total two through five with nonnegative entries satisfying three times each entry at most five times its width. Give each such vector a nonnegative rational weight Xᵤ.

    Σ Xᵤ uⱼ(uₖ−[j=k]) = 20aⱼ(aₖ−[j=k])      (j ≤ k) .

    Σ Xᵤ uⱼ ≤ 270aⱼ ,      Σ Xᵤ [uⱼ=5] ≤ 3    (aⱼ=3) .

A zero right side in a moment equality means every allowed type has zero coefficient there, so these equations can be removed. First-moment upper bounds permit omission of singleton rows. Each actual colour yields a feasible point. The minimum therefore supplies a valid lower bound.

Minimize the weighted sum of q from Section 9. Below total five the original price is the factorial of the total. At total five it is the sum of the w entries, all zero when a single cell is fully occupied.

## 29   Negative objective coefficients

For example, under schedule D an old mixed row with just two occurrences in a width-three cell has original price two and adjustment negative four. Its objective coefficient is negative two. This case detects accidental clipping of negative costs.

Every retained vector contributes at least two ordered pairs. Summing diagonal moments and both directions of the off-diagonal moments gives 2200. Each variable is at most 1100, and the feasible polytope is bounded. No integrality of optimal multiplicities is presumed.

Dual multipliers on equalities have unrestricted signs. Those on upper bounds are nonpositive. For every column the dual value must be at most its signed cost. The checker then verifies primal feasibility and objective equality. These operations use rational arithmetic alone.

## 30   From rows to the whole matrix

Let Lₕ be the minimum over split profiles of support at most h without a ten. The exceptional ten has minimum four hundred for every schedule. With at least two tens the paired theorem already gives combined deficit at least eighty. First assume at most one ten.

At order two exactly one ten is impossible, giving directed lower bound 2L₂. At higher orders take the smaller of the two candidates below. This step retains transposition symmetry and uses the same schedule on both sides.

    min( h Lₕ , 400+(h−1)Lₕ ) .

       h   y   Lₕ   Σ T ≥   D+D′ ≥

       2   C   2200/3   4400/3   74

       3   D   720   1840   92

       4   D   520   1960   98

       5   D   920/3   4600/3   77

The last column doubles the directed estimate, divides by forty and rounds up. When multiple tens are allowed, the conclusions for h three and four must be capped at eighty in this argument.

## 31   Matrices near the total bound

Suppose assignments are inequivalent with total from 1024 through 1026. Their combined deficit is at most 76. Section 30 first rules out two tens and then all orders at least three. A ten at order two would require a second ten and is also excluded.

The remaining binary candidates have these row minima under C. Since all line sums are eleven there are four directed split rows in total, all with the same multiset of widths.

       a   2,9   3,8   4,7   5,6

       Tᶜ ≥   2200/3   960   1120   1200

       D+D′ ≥   74   96   112   120

Only 2,9 remains. After relabelling the two diagonal entries of the residual square are nine and the two off-diagonal entries are two. Three other colours agree exactly. Ten rim vertices move in each direction between the two classes.

This describes necessary structure only. Feasible rational profiles do not furnish graph realizations.

## 32   A limit for a uniform schedule

Consider a restricted optimization goal. Exclude tens and require a common nonnegative weight function across split profiles. For each profile multiply its minimum row cost by its support n. Call the minimum of these products Λ.

Schedule E gives Λ equal to 47800/33. To prove optimality among such schedules, take two feasible rational points. Their net transfer coefficients vanish for every width except two. Write x for the price coefficient at width two in an arbitrary schedule.

    Λ ≤ min( 2(2120/3+40x) , 5(360−160x) ) .

The lines have opposite slopes and cross at x equal to 29/66. The smaller is maximized at the crossing, attained by the profile certificates for E. The argument determines the width-two coefficient at optimality and leaves open uniqueness at other widths.

## 33   The two controlling solutions

Use widths 0,0,0,2,9 for the first solution. Each five-digit string records the selected counts. The last two columns give the second solution for widths 2,2,2,2,3. Unlisted variables vanish.

       u   X   u′   X′

       00005   212/3   00004   5/2

       00011   920/3   00013   10/3

       00012   20/3   00030   20/3

       00032   20/3   00102   5

       —   —   00300   20/3

       —   —   01112   15/2

       —   —   03000   10/3

       —   —   03001   10/3

       —   —   10112   15/2

       —   —   11012   15/2

       —   —   11102   15/2

       —   —   11111   65

       —   —   20000   10

       —   —   30001   10/3

In the first solution the width-nine contributions at 00012 and 00032 cancel. The width-three transfers in the second cancel as well. The verifier checks these statements at each width along with all moments.

## 34   Scope of the results

For two LocalData records at one core, see Q606.comparison and Q606.alternative. Transfer606.combined controls the budget. Profile606.allFive and Boundary606.finalBound handle full splitting and the final binary obstruction. The proof scales prices by twenty and calls no external optimizer.

Sections 27 through 33 require a separate run of check.py. It verifies 180 optimality certificates and two controlling solutions with rational arithmetic. The binary necessity result and optimal uniform schedule use these certificates and have not been added to Lean.

The atlas gives five objective values per profile. B₀ is the original price of the chosen primal solution, Δ the net adjustment and J the dual contribution from upper bounds. Tight columns include unused variables of zero reduced cost.

The results compare assignments at one pentagon and do not decide existence at degree 57.

## Intersection profile 01    0,0,0,1,10

### 2 positive cells, 8 types and 2 nontrivial moments

       y   B₀   Δ   T   J   #X   tight

       A   2200   -1800   400   0   2   7

       B   2200   -1800   400   0   2   7

       C   2200   -1800   400   0   2   7

       D   2200   -1800   400   0   2   7

       E   2200   -1800   400   0   2   7

The largest of the five lower bounds here is 400, attained by A. Its chosen primal point has net adjustment -1800. The next table separates the totals of w on old mixed and old monochromatic rows by width.

       a   mixed   mono   y(a)   Δ

       1   0   0   1   0

       10   1800   0   1   -1800

Equality multipliers give 400 and upper bounds give 0, matching the primal value 400. Separate row maxima cannot be added globally. Each cell must retain the same weight under transposition.

Section 22 handles this exception separately. It is excluded from the uniform optimization.

## Intersection profile 02    0,0,0,2,9

### 2 positive cells, 15 types and 3 nontrivial moments

       y   B₀   Δ   T   J   #X   tight

       A   1360   -640   720   0   3   12

       B   4000/3   -1850/3   2150/3   0   3   8

       C   4000/3   -600   2200/3   0   3   13

       D   4000/3   -1840/3   720   0   3   8

       E   4000/3   -6700/11   23900/33   0   3   8

The largest of the five lower bounds here is 2200/3, attained by C. Its chosen primal point has net adjustment -600. The next table separates the totals of w on old mixed and old monochromatic rows by width.

       a   mixed   mono   y(a)   Δ

       2   0   40   2/3   80/3

       9   640   40/3   1   -1880/3

Equality multipliers give 2200/3 and upper bounds give 0, matching the primal value 2200/3. Separate row maxima cannot be added globally. Each cell must retain the same weight under transposition.

    nTᴱ = 47800/33 ,      nTᴱ − 47800/33 = 0 .

## Intersection profile 03    0,0,0,3,8

### 2 positive cells, 18 types and 3 nontrivial moments

       y   B₀   Δ   T   J   #X   tight

       A   1980   -1020   960   0   4   14

       B   1920   -1008   912   0   3   13

       C   1980   -1020   960   0   4   14

       D   1920   -1080   840   0   3   13

       E   1920   -1080   840   0   3   13

The largest of the five lower bounds here is 960, attained by A. Its chosen primal point has net adjustment -1020. The next table separates the totals of w on old mixed and old monochromatic rows by width.

       a   mixed   mono   y(a)   Δ

       3   60   0   1   -60

       8   960   0   1   -960

Equality multipliers give 960 and upper bounds give 0, matching the primal value 960. Separate row maxima cannot be added globally. Each cell must retain the same weight under transposition.

    nTᴱ = 1680 ,      nTᴱ − 47800/33 = 7640/33 .

## Intersection profile 04    0,0,0,4,7

### 2 positive cells, 18 types and 3 nontrivial moments

       y   B₀   Δ   T   J   #X   tight

       A   1960   -840   1120   0   3   14

       B   1960   -840   1120   0   3   14

       C   1960   -840   1120   0   3   14

       D   1960   -840   1120   0   3   14

       E   1960   -840   1120   0   3   14

The largest of the five lower bounds here is 1120, attained by A. Its chosen primal point has net adjustment -840. The next table separates the totals of w on old mixed and old monochromatic rows by width.

       a   mixed   mono   y(a)   Δ

       4   0   0   1   0

       7   840   0   1   -840

Equality multipliers give 1120 and upper bounds give 0, matching the primal value 1120. Separate row maxima cannot be added globally. Each cell must retain the same weight under transposition.

    nTᴱ = 2240 ,      nTᴱ − 47800/33 = 26120/33 .

## Intersection profile 05    0,0,0,5,6

### 2 positive cells, 18 types and 3 nontrivial moments

       y   B₀   Δ   T   J   #X   tight

       A   1800   -600   1200   0   3   14

       B   1800   -600   1200   0   3   14

       C   1800   -600   1200   0   3   14

       D   1800   -600   1200   0   3   14

       E   1800   -600   1200   0   3   14

The largest of the five lower bounds here is 1200, attained by A. Its chosen primal point has net adjustment -600. The next table separates the totals of w on old mixed and old monochromatic rows by width.

       a   mixed   mono   y(a)   Δ

       5   0   0   1   0

       6   600   0   1   -600

Equality multipliers give 1200 and upper bounds give 0, matching the primal value 1200. Separate row maxima cannot be added globally. Each cell must retain the same weight under transposition.

    nTᴱ = 2400 ,      nTᴱ − 47800/33 = 31400/33 .

## Intersection profile 06    0,0,1,1,9

### 3 positive cells, 16 types and 4 nontrivial moments

       y   B₀   Δ   T   J   #X   tight

       A   1920   -1200   720   0   4   11

       B   1920   -1200   720   0   4   11

       C   1920   -1200   720   0   4   11

       D   1920   -1200   720   0   4   11

       E   1920   -1200   720   0   4   11

The largest of the five lower bounds here is 720, attained by A. Its chosen primal point has net adjustment -1200. The next table separates the totals of w on old mixed and old monochromatic rows by width.

       a   mixed   mono   y(a)   Δ

       1   0   0   1   0

       9   1320   120   1   -1200

Equality multipliers give 720 and upper bounds give 0, matching the primal value 720. Separate row maxima cannot be added globally. Each cell must retain the same weight under transposition.

    nTᴱ = 2160 ,      nTᴱ − 47800/33 = 23480/33 .

## Intersection profile 07    0,0,1,2,8

### 3 positive cells, 28 types and 5 nontrivial moments

       y   B₀   Δ   T   J   #X   tight

       A   1040   -160   880   0   4   16

       B   1040   -190   850   0   4   12

       C   1040   -520/3   2600/3   0   4   11

       D   1040   -560/3   2560/3   0   4   12

       E   1040   -6020/33   28300/33   0   4   11

The largest of the five lower bounds here is 880, attained by A. Its chosen primal point has net adjustment -160. The next table separates the totals of w on old mixed and old monochromatic rows by width.

       a   mixed   mono   y(a)   Δ

       1   0   0   1   0

       2   0   40   1   40

       8   240   40   1   -200

Equality multipliers give 880 and upper bounds give 0, matching the primal value 880. Separate row maxima cannot be added globally. Each cell must retain the same weight under transposition.

    nTᴱ = 28300/11 ,      nTᴱ − 47800/33 = 37100/33 .

## Intersection profile 08    0,0,1,3,7

### 3 positive cells, 32 types and 5 nontrivial moments

       y   B₀   Δ   T   J   #X   tight

       A   880   120   1000   0   5   18

       B   940   60   1000   0   5   17

       C   880   120   1000   0   5   18

       D   940   60   1000   0   5   18

       E   940   60   1000   0   5   18

The largest of the five lower bounds here is 1000, attained by A. Its chosen primal point has net adjustment 120. The next table separates the totals of w on old mixed and old monochromatic rows by width.

       a   mixed   mono   y(a)   Δ

       1   0   0   1   0

       3   0   60   1   60

       7   0   60   1   60

Equality multipliers give 1000 and upper bounds give 0, matching the primal value 1000. Separate row maxima cannot be added globally. Each cell must retain the same weight under transposition.

    nTᴱ = 3000 ,      nTᴱ − 47800/33 = 51200/33 .

## Intersection profile 09    0,0,1,4,6

### 3 positive cells, 32 types and 5 nontrivial moments

       y   B₀   Δ   T   J   #X   tight

       A   880   160   1040   0   5   18

       B   880   160   1040   0   5   18

       C   880   160   1040   0   5   18

       D   880   160   1040   0   5   18

       E   880   160   1040   0   5   18

The largest of the five lower bounds here is 1040, attained by A. Its chosen primal point has net adjustment 160. The next table separates the totals of w on old mixed and old monochromatic rows by width.

       a   mixed   mono   y(a)   Δ

       1   0   0   1   0

       4   0   80   1   80

       6   0   80   1   80

Equality multipliers give 1040 and upper bounds give 0, matching the primal value 1040. Separate row maxima cannot be added globally. Each cell must retain the same weight under transposition.

    nTᴱ = 3120 ,      nTᴱ − 47800/33 = 55160/33 .

## Intersection profile 10    0,0,1,5,5

### 3 positive cells, 32 types and 5 nontrivial moments

       y   B₀   Δ   T   J   #X   tight

       A   800   200   1000   0   4   15

       B   800   200   1000   0   4   15

       C   800   200   1000   0   4   15

       D   800   200   1000   0   4   15

       E   800   200   1000   0   4   15

The largest of the five lower bounds here is 1000, attained by A. Its chosen primal point has net adjustment 200. The next table separates the totals of w on old mixed and old monochromatic rows by width.

       a   mixed   mono   y(a)   Δ

       1   0   0   1   0

       5   0   200   1   200

Equality multipliers give 1000 and upper bounds give 0, matching the primal value 1000. Separate row maxima cannot be added globally. Each cell must retain the same weight under transposition.

    nTᴱ = 3000 ,      nTᴱ − 47800/33 = 51200/33 .

## Intersection profile 11    0,0,2,2,7

### 3 positive cells, 44 types and 6 nontrivial moments

       y   B₀   Δ   T   J   #X   tight

       A   1440   -480   960   0   5   22

       B   1440   -540   900   0   5   14

       C   1440   -1520/3   2800/3   0   5   12

       D   1440   -1600/3   2720/3   0   5   14

       E   1440   -17320/33   30200/33   0   5   12

The largest of the five lower bounds here is 960, attained by A. Its chosen primal point has net adjustment -480. The next table separates the totals of w on old mixed and old monochromatic rows by width.

       a   mixed   mono   y(a)   Δ

       2   0   80   1   80

       7   640   80   1   -560

Equality multipliers give 960 and upper bounds give 0, matching the primal value 960. Separate row maxima cannot be added globally. Each cell must retain the same weight under transposition.

    nTᴱ = 30200/11 ,      nTᴱ − 47800/33 = 42800/33 .

## Intersection profile 12    0,0,2,3,6

### 3 positive cells, 48 types and 6 nontrivial moments

       y   B₀   Δ   T   J   #X   tight

       A   1120   -160   960   0   5   24

       B   1200   -254   946   0   6   18

       C   1200   -760/3   2840/3   0   6   19

       D   880   280/3   2920/3   0   6   19

       E   880   3220/33   32260/33   0   6   19

The largest of the five lower bounds here is 32260/33, attained by E. Its chosen primal point has net adjustment 3220/33. The next table separates the totals of w on old mixed and old monochromatic rows by width.

       a   mixed   mono   y(a)   Δ

       2   0   40   29/66   580/33

       3   80   40   2   -80

       6   160   320   1   160

Equality multipliers give 32260/33 and upper bounds give 0, matching the primal value 32260/33. Separate row maxima cannot be added globally. Each cell must retain the same weight under transposition.

    nTᴱ = 32260/11 ,      nTᴱ − 47800/33 = 48980/33 .

## Intersection profile 13    0,0,2,4,5

### 3 positive cells, 48 types and 6 nontrivial moments

       y   B₀   Δ   T   J   #X   tight

       A   780   100   880   0   6   24

       B   800   50   850   0   5   18

       C   800   200/3   2600/3   0   5   18

       D   800   160/3   2560/3   0   5   18

       E   800   1900/33   28300/33   0   5   18

The largest of the five lower bounds here is 880, attained by A. Its chosen primal point has net adjustment 100. The next table separates the totals of w on old mixed and old monochromatic rows by width.

       a   mixed   mono   y(a)   Δ

       2   40   0   1   -40

       4   80   160   1   80

       5   100   160   1   60

Equality multipliers give 880 and upper bounds give 0, matching the primal value 880. Separate row maxima cannot be added globally. Each cell must retain the same weight under transposition.

    nTᴱ = 28300/11 ,      nTᴱ − 47800/33 = 37100/33 .

## Intersection profile 14    0,0,3,3,5

### 3 positive cells, 52 types and 6 nontrivial moments

       y   B₀   Δ   T   J   #X   tight

       A   540   300   840   0   5   26

       B   560   328   888   0   5   24

       C   540   300   840   0   5   26

       D   3720/7   3000/7   960   0   6   25

       E   3720/7   3000/7   960   0   6   25

The largest of the five lower bounds here is 960, attained by D. Its chosen primal point has net adjustment 3000/7. The next table separates the totals of w on old mixed and old monochromatic rows by width.

       a   mixed   mono   y(a)   Δ

       3   480/7   1200/7   2   1440/7

       5   0   1560/7   1   1560/7

Equality multipliers give 960 and upper bounds give 0, matching the primal value 960. Separate row maxima cannot be added globally. Each cell must retain the same weight under transposition.

    nTᴱ = 2880 ,      nTᴱ − 47800/33 = 47240/33 .

## Intersection profile 15    0,0,3,4,4

### 3 positive cells, 52 types and 6 nontrivial moments

       y   B₀   Δ   T   J   #X   tight

       A   400   400   800   0   6   15

       B   440   376   816   0   6   14

       C   400   400   800   0   6   15

       D   568   272   840   0   6   26

       E   568   272   840   0   6   26

The largest of the five lower bounds here is 840, attained by D. Its chosen primal point has net adjustment 272. The next table separates the totals of w on old mixed and old monochromatic rows by width.

       a   mixed   mono   y(a)   Δ

       3   72   48   2   -48

       4   0   320   1   320

Equality multipliers give 840 and upper bounds give 0, matching the primal value 840. Separate row maxima cannot be added globally. Each cell must retain the same weight under transposition.

    nTᴱ = 2520 ,      nTᴱ − 47800/33 = 35360/33 .

## Intersection profile 16    0,1,1,1,8

### 4 positive cells, 31 types and 7 nontrivial moments

       y   B₀   Δ   T   J   #X   tight

       A   1840   -1040   800   0   5   16

       B   1840   -1040   800   0   5   16

       C   1840   -1040   800   0   5   16

       D   1840   -1040   800   0   5   16

       E   1840   -1040   800   0   5   16

The largest of the five lower bounds here is 800, attained by A. Its chosen primal point has net adjustment -1040. The next table separates the totals of w on old mixed and old monochromatic rows by width.

       a   mixed   mono   y(a)   Δ

       1   0   0   1   0

       8   1080   40   1   -1040

Equality multipliers give 800 and upper bounds give 0, matching the primal value 800. Separate row maxima cannot be added globally. Each cell must retain the same weight under transposition.

    nTᴱ = 3200 ,      nTᴱ − 47800/33 = 57800/33 .

## Intersection profile 17    0,1,1,2,7

### 4 positive cells, 51 types and 8 nontrivial moments

       y   B₀   Δ   T   J   #X   tight

       A   920   -40   880   0   7   21

       B   920   -70   850   0   7   17

       C   920   -160/3   2600/3   0   7   16

       D   920   -200/3   2560/3   0   7   17

       E   920   -2060/33   28300/33   0   7   16

The largest of the five lower bounds here is 880, attained by A. Its chosen primal point has net adjustment -40. The next table separates the totals of w on old mixed and old monochromatic rows by width.

       a   mixed   mono   y(a)   Δ

       1   0   0   1   0

       2   0   40   1   40

       7   160   80   1   -80

Equality multipliers give 880 and upper bounds give 0, matching the primal value 880. Separate row maxima cannot be added globally. Each cell must retain the same weight under transposition.

    nTᴱ = 113200/33 ,      nTᴱ − 47800/33 = 21800/11 .

## Intersection profile 18    0,1,1,3,6

### 4 positive cells, 56 types and 8 nontrivial moments

       y   B₀   Δ   T   J   #X   tight

       A   840   40   880   0   8   23

       B   840   56   896   0   8   22

       C   840   40   880   0   8   23

       D   780   140   920   0   8   24

       E   780   140   920   0   8   24

The largest of the five lower bounds here is 920, attained by D. Its chosen primal point has net adjustment 140. The next table separates the totals of w on old mixed and old monochromatic rows by width.

       a   mixed   mono   y(a)   Δ

       1   0   0   1   0

       3   60   60   2   0

       6   80   220   1   140

Equality multipliers give 920 and upper bounds give 0, matching the primal value 920. Separate row maxima cannot be added globally. Each cell must retain the same weight under transposition.

    nTᴱ = 3680 ,      nTᴱ − 47800/33 = 73640/33 .

## Intersection profile 19    0,1,1,4,5

### 4 positive cells, 56 types and 8 nontrivial moments

       y   B₀   Δ   T   J   #X   tight

       A   640   160   800   0   5   18

       B   640   160   800   0   5   18

       C   640   160   800   0   5   18

       D   640   160   800   0   5   18

       E   640   160   800   0   5   18

The largest of the five lower bounds here is 800, attained by A. Its chosen primal point has net adjustment 160. The next table separates the totals of w on old mixed and old monochromatic rows by width.

       a   mixed   mono   y(a)   Δ

       1   0   0   1   0

       4   120   120   1   0

       5   0   160   1   160

Equality multipliers give 800 and upper bounds give 0, matching the primal value 800. Separate row maxima cannot be added globally. Each cell must retain the same weight under transposition.

    nTᴱ = 3200 ,      nTᴱ − 47800/33 = 57800/33 .

## Intersection profile 20    0,1,2,2,6

### 4 positive cells, 76 types and 9 nontrivial moments

       y   B₀   Δ   T   J   #X   tight

       A   1000   -200   800   0   7   27

       B   2920/3   -620/3   2300/3   0   9   20

       C   1000   -200   800   0   7   30

       D   2920/3   -200   2320/3   0   9   20

       E   2920/3   -6320/33   8600/11   0   9   20

The largest of the five lower bounds here is 800, attained by A. Its chosen primal point has net adjustment -200. The next table separates the totals of w on old mixed and old monochromatic rows by width.

       a   mixed   mono   y(a)   Δ

       1   0   0   1   0

       2   40   40   1   0

       6   320   120   1   -200

Equality multipliers give 800 and upper bounds give 0, matching the primal value 800. Separate row maxima cannot be added globally. Each cell must retain the same weight under transposition.

    nTᴱ = 34400/11 ,      nTᴱ − 47800/33 = 55400/33 .

## Intersection profile 21    0,1,2,3,5

### 4 positive cells, 81 types and 9 nontrivial moments

       y   B₀   Δ   T   J   #X   tight

       A   490   190   680   0   8   26

       B   490   160   650   0   7   18

       C   490   530/3   2000/3   0   7   20

       D   490   490/3   1960/3   0   7   25

       E   490   5530/33   21700/33   0   7   25

The largest of the five lower bounds here is 680, attained by A. Its chosen primal point has net adjustment 190. The next table separates the totals of w on old mixed and old monochromatic rows by width.

       a   mixed   mono   y(a)   Δ

       1   0   0   1   0

       2   40   0   1   -40

       3   20   100   1   80

       5   30   180   1   150

Equality multipliers give 680 and upper bounds give 0, matching the primal value 680. Separate row maxima cannot be added globally. Each cell must retain the same weight under transposition.

    nTᴱ = 86800/33 ,      nTᴱ − 47800/33 = 13000/11 .

## Intersection profile 22    0,1,2,4,4

### 4 positive cells, 81 types and 9 nontrivial moments

       y   B₀   Δ   T   J   #X   tight

       A   360   280   640   0   7   20

       B   2440/7   2230/7   4670/7   0   8   16

       C   360   880/3   1960/3   0   7   20

       D   360   920/3   2000/3   0   7   16

       E   360   9980/33   21860/33   0   7   15

The largest of the five lower bounds here is 4670/7, attained by B. Its chosen primal point has net adjustment 2230/7. The next table separates the totals of w on old mixed and old monochromatic rows by width.

       a   mixed   mono   y(a)   Δ

       1   0   0   1   0

       2   0   40   1/4   10

       4   0   2160/7   1   2160/7

Equality multipliers give 4670/7 and upper bounds give 0, matching the primal value 4670/7. Separate row maxima cannot be added globally. Each cell must retain the same weight under transposition.

    nTᴱ = 87440/33 ,      nTᴱ − 47800/33 = 39640/33 .

## Intersection profile 23    0,1,3,3,4

### 4 positive cells, 86 types and 9 nontrivial moments

       y   B₀   Δ   T   J   #X   tight

       A   305   305   610   0   9   18

       B   395   239   634   0   9   16

       C   305   305   610   0   9   18

       D   420   240   660   0   9   21

       E   420   240   660   0   9   21

The largest of the five lower bounds here is 660, attained by D. Its chosen primal point has net adjustment 240. The next table separates the totals of w on old mixed and old monochromatic rows by width.

       a   mixed   mono   y(a)   Δ

       1   0   0   1   0

       3   100   140   2   80

       4   0   160   1   160

Equality multipliers give 660 and upper bounds give 0, matching the primal value 660. Separate row maxima cannot be added globally. Each cell must retain the same weight under transposition.

    nTᴱ = 2640 ,      nTᴱ − 47800/33 = 39320/33 .

## Intersection profile 24    0,2,2,2,5

### 4 positive cells, 106 types and 10 nontrivial moments

       y   B₀   Δ   T   J   #X   tight

       A   660   -100   560   0   8   33

       B   320   230   550   0   5   20

       C   510   90   600   0   9   38

       D   320   240   560   0   5   20

       E   320   2780/11   6300/11   0   5   20

The largest of the five lower bounds here is 600, attained by C. Its chosen primal point has net adjustment 90. The next table separates the totals of w on old mixed and old monochromatic rows by width.

       a   mixed   mono   y(a)   Δ

       2   60   60   2/3   0

       5   90   180   1   90

Equality multipliers give 600 and upper bounds give 0, matching the primal value 600. Separate row maxima cannot be added globally. Each cell must retain the same weight under transposition.

    nTᴱ = 25200/11 ,      nTᴱ − 47800/33 = 27800/33 .

## Intersection profile 25    0,2,2,3,4

### 4 positive cells, 111 types and 10 nontrivial moments

       y   B₀   Δ   T   J   #X   tight

       A   320   160   480   0   8   22

       B   4240/9   596/9   1612/3   0   7   23

       C   320   560/3   1520/3   0   8   22

       D   4240/9   440/9   520   0   7   23

       E   4240/9   5680/99   17440/33   0   7   23

The largest of the five lower bounds here is 1612/3, attained by B. Its chosen primal point has net adjustment 596/9. The next table separates the totals of w on old mixed and old monochromatic rows by width.

       a   mixed   mono   y(a)   Δ

       2   0   80   1/4   20

       3   80   40   7/5   -56

       4   160/9   120   1   920/9

Equality multipliers give 1612/3 and upper bounds give 0, matching the primal value 1612/3. Separate row maxima cannot be added globally. Each cell must retain the same weight under transposition.

    nTᴱ = 69760/33 ,      nTᴱ − 47800/33 = 7320/11 .

## Intersection profile 26    0,2,3,3,3

### 4 positive cells, 116 types and 10 nontrivial moments

       y   B₀   Δ   T   J   #X   tight

       A   265   185   450   0   10   20

       B   400   94   494   0   10   16

       C   265   595/3   1390/3   0   10   20

       D   2120/3   -520/3   1600/3   0   10   38

       E   2120/3   -1860/11   17740/33   0   10   38

The largest of the five lower bounds here is 17740/33, attained by E. Its chosen primal point has net adjustment -1860/11. The next table separates the totals of w on old mixed and old monochromatic rows by width.

       a   mixed   mono   y(a)   Δ

       2   0   40   29/66   580/33

       3   680/3   400/3   2   -560/3

Equality multipliers give 17740/33 and upper bounds give 0, matching the primal value 17740/33. Separate row maxima cannot be added globally. Each cell must retain the same weight under transposition.

    nTᴱ = 70960/33 ,      nTᴱ − 47800/33 = 7720/11 .

## Intersection profile 27    1,1,1,1,7

### 5 positive cells, 58 types and 11 nontrivial moments

       y   B₀   Δ   T   J   #X   tight

       A   1480   -680   800   0   9   24

       B   1480   -680   800   0   9   24

       C   1480   -680   800   0   9   24

       D   1480   -680   800   0   9   24

       E   1480   -680   800   0   9   24

The largest of the five lower bounds here is 800, attained by A. Its chosen primal point has net adjustment -680. The next table separates the totals of w on old mixed and old monochromatic rows by width.

       a   mixed   mono   y(a)   Δ

       1   0   0   1   0

       7   760   80   1   -680

Equality multipliers give 800 and upper bounds give 0, matching the primal value 800. Separate row maxima cannot be added globally. Each cell must retain the same weight under transposition.

    nTᴱ = 4000 ,      nTᴱ − 47800/33 = 84200/33 .

## Intersection profile 28    1,1,1,2,6

### 5 positive cells, 90 types and 12 nontrivial moments

       y   B₀   Δ   T   J   #X   tight

       A   880   -160   720   0   9   27

       B   2440/3   -290/3   2150/3   0   9   24

       C   2440/3   -80   2200/3   0   9   29

       D   2440/3   -280/3   720   0   9   24

       E   2440/3   -980/11   23900/33   0   9   24

The largest of the five lower bounds here is 2200/3, attained by C. Its chosen primal point has net adjustment -80. The next table separates the totals of w on old mixed and old monochromatic rows by width.

       a   mixed   mono   y(a)   Δ

       1   0   0   1   0

       2   0   40   2/3   80/3

       6   240   400/3   1   -320/3

Equality multipliers give 2200/3 and upper bounds give 0, matching the primal value 2200/3. Separate row maxima cannot be added globally. Each cell must retain the same weight under transposition.

    nTᴱ = 119500/33 ,      nTᴱ − 47800/33 = 23900/11 .

## Intersection profile 29    1,1,1,3,5

### 5 positive cells, 96 types and 12 nontrivial moments

       y   B₀   Δ   T   J   #X   tight

       A   480   120   600   0   9   22

       B   420   180   600   0   8   22

       C   480   120   600   0   9   22

       D   420   180   600   0   8   31

       E   420   180   600   0   8   31

The largest of the five lower bounds here is 600, attained by A. Its chosen primal point has net adjustment 120. The next table separates the totals of w on old mixed and old monochromatic rows by width.

       a   mixed   mono   y(a)   Δ

       1   0   0   1   0

       3   0   60   1   60

       5   120   180   1   60

Equality multipliers give 600 and upper bounds give 0, matching the primal value 600. Separate row maxima cannot be added globally. Each cell must retain the same weight under transposition.

    nTᴱ = 3000 ,      nTᴱ − 47800/33 = 51200/33 .

## Intersection profile 30    1,1,1,4,4

### 5 positive cells, 96 types and 12 nontrivial moments

       y   B₀   Δ   T   J   #X   tight

       A   2160/7   2160/7   4320/7   0   12   18

       B   2160/7   2160/7   4320/7   0   12   18

       C   2160/7   2160/7   4320/7   0   12   18

       D   2160/7   2160/7   4320/7   0   12   18

       E   2160/7   2160/7   4320/7   0   12   18

The largest of the five lower bounds here is 4320/7, attained by A. Its chosen primal point has net adjustment 2160/7. The next table separates the totals of w on old mixed and old monochromatic rows by width.

       a   mixed   mono   y(a)   Δ

       1   0   0   1   0

       4   0   2160/7   1   2160/7

Equality multipliers give 4320/7 and upper bounds give 0, matching the primal value 4320/7. Separate row maxima cannot be added globally. Each cell must retain the same weight under transposition.

    nTᴱ = 21600/7 ,      nTᴱ − 47800/33 = 378200/231 .

## Intersection profile 31    1,1,2,2,5

### 5 positive cells, 128 types and 13 nontrivial moments

       y   B₀   Δ   T   J   #X   tight

       A   460   60   520   0   10   37

       B   280   220   500   0   9   27

       C   280   760/3   1600/3   0   9   42

       D   280   680/3   1520/3   0   9   27

       E   280   7760/33   17000/33   0   9   27

The largest of the five lower bounds here is 1600/3, attained by C. Its chosen primal point has net adjustment 760/3. The next table separates the totals of w on old mixed and old monochromatic rows by width.

       a   mixed   mono   y(a)   Δ

       1   0   0   1   0

       2   0   80   2/3   160/3

       5   0   200   1   200

Equality multipliers give 1600/3 and upper bounds give 0, matching the primal value 1600/3. Separate row maxima cannot be added globally. Each cell must retain the same weight under transposition.

    nTᴱ = 85000/33 ,      nTᴱ − 47800/33 = 12400/11 .

## Intersection profile 32    1,1,2,3,4

### 5 positive cells, 134 types and 13 nontrivial moments

       y   B₀   Δ   T   J   #X   tight

       A   1880/7   1320/7   3200/7   0   13   20

       B   1240/3   74   1462/3   0   12   25

       C   1880/7   4240/21   9880/21   0   13   20

       D   1240/3   160/3   1400/3   0   12   25

       E   1240/3   1900/33   5180/11   0   12   25

The largest of the five lower bounds here is 1462/3, attained by B. Its chosen primal point has net adjustment 74. The next table separates the totals of w on old mixed and old monochromatic rows by width.

       a   mixed   mono   y(a)   Δ

       1   0   0   1   0

       2   0   40   1/4   10

       3   80   40   7/5   -56

       4   0   120   1   120

Equality multipliers give 1462/3 and upper bounds give 0, matching the primal value 1462/3. Separate row maxima cannot be added globally. Each cell must retain the same weight under transposition.

    nTᴱ = 25900/11 ,      nTᴱ − 47800/33 = 29900/33 .

## Intersection profile 33    1,1,3,3,3

### 5 positive cells, 140 types and 13 nontrivial moments

       y   B₀   Δ   T   J   #X   tight

       A   210   210   420   0   13   22

       B   360   84   444   0   13   19

       C   210   210   420   0   13   22

       D   4880/7   -1520/7   480   0   13   41

       E   4880/7   -1520/7   480   0   13   41

The largest of the five lower bounds here is 480, attained by D. Its chosen primal point has net adjustment -1520/7. The next table separates the totals of w on old mixed and old monochromatic rows by width.

       a   mixed   mono   y(a)   Δ

       1   0   0   1   0

       3   1640/7   880/7   2   -1520/7

Equality multipliers give 480 and upper bounds give 0, matching the primal value 480. Separate row maxima cannot be added globally. Each cell must retain the same weight under transposition.

    nTᴱ = 2400 ,      nTᴱ − 47800/33 = 31400/33 .

## Intersection profile 34    1,2,2,2,4

### 5 positive cells, 172 types and 14 nontrivial moments

       y   B₀   Δ   T   J   #X   tight

       A   280   40   320   0   9   27

       B   280   130   410   0   9   34

       C   280   80   360   0   9   18

       D   280   120   400   0   9   34

       E   280   1180/11   4260/11   0   9   17

The largest of the five lower bounds here is 410, attained by B. Its chosen primal point has net adjustment 130. The next table separates the totals of w on old mixed and old monochromatic rows by width.

       a   mixed   mono   y(a)   Δ

       1   0   0   1   0

       2   120   0   1/4   -30

       4   0   160   1   160

Equality multipliers give 410 and upper bounds give 0, matching the primal value 410. Separate row maxima cannot be added globally. Each cell must retain the same weight under transposition.

    nTᴱ = 21300/11 ,      nTᴱ − 47800/33 = 16100/33 .

## Intersection profile 35    1,2,2,3,3

### 5 positive cells, 178 types and 14 nontrivial moments

       y   B₀   Δ   T   J   #X   tight

       A   1600/7   480/7   2080/7   0   14   22

       B   380   -36   344   0   12   29

       C   1600/7   2000/21   6800/21   0   14   22

       D   380   -160/3   980/3   0   12   29

       E   380   -1480/33   11060/33   0   12   29

The largest of the five lower bounds here is 344, attained by B. Its chosen primal point has net adjustment -36. The next table separates the totals of w on old mixed and old monochromatic rows by width.

       a   mixed   mono   y(a)   Δ

       1   0   0   1   0

       2   0   80   1/4   20

       3   140   100   7/5   -56

Equality multipliers give 344 and upper bounds give 0, matching the primal value 344. Separate row maxima cannot be added globally. Each cell must retain the same weight under transposition.

    nTᴱ = 55300/33 ,      nTᴱ − 47800/33 = 2500/11 .

## Intersection profile 36    2,2,2,2,3

### 5 positive cells, 222 types and 15 nontrivial moments

       y   B₀   Δ   T   J   #X   tight

       A   280   -120   160   0   10   35

       B   280   16   296   0   10   43

       C   280   -200/3   640/3   0   10   23

       D   39800/103   -24640/309   920/3   0   15   86

       E   600   -10240/33   9560/33   0   10   56

The largest of the five lower bounds here is 920/3, attained by D. Its chosen primal point has net adjustment -24640/309. The next table separates the totals of w on old mixed and old monochromatic rows by width.

       a   mixed   mono   y(a)   Δ

       2   2680/103   13800/103   1/3   11120/309

       3   9160/103   3200/103   2   -11920/103

Equality multipliers give 920/3 and upper bounds give 0, matching the primal value 920/3. Separate row maxima cannot be added globally. Each cell must retain the same weight under transposition.

    nTᴱ = 47800/33 ,      nTᴱ − 47800/33 = 0 .
