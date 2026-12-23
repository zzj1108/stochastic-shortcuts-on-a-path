# 608　Loss under full splitting and limits of row estimates

Zijia Zhang　·　2026-12-23　·　Working paper, not peer reviewed. Directed by the author with research, proof and writing assistance from ChatGPT.

### Bidirectional costs, extreme profiles and a seven-orbit certificate

On the external neighbourhoods of one pentagon, take two five-colour assignments balanced in each group and constant on rim edges. Let M and M′ count their monochromatic far rows.

> **A total of 1021 or more forces a unique relabelling. With no entire rim class in common, the total is at most 1016. At equality in the latter bound every intersection has width one through three and the monochromatic far sets are disjoint.**

Lean derives these claims from graph and colouring hypotheses. The proof selects a union of intersections by width for each old colour. Independent rational arithmetic proves a limit for methods pricing repetitions one cell at a time.

## 01   The remaining shape

In comparing colour partitions, an unchanged class allows deletion of its corresponding row and column. Study 607 showed that when one class agrees, a total above 1020 forces every other class to match as well.

Yet a colour may be distributed among all five new colours. In a particularly even example, each old class gives two units to each of four new colours and three to the fifth. This matrix has the prescribed margins and largest entry only three. A comparison based on a single large intersection has little leverage.

We separate products between cells from repetitions within cells. The former can be counted by merging cells. The latter are invariant under transposition. Most of the proof concerns the balance of these terms at monochromatic vertices, where the usual repetition fee vanishes.

## 02   Graph assumptions and local data

Let G be a hypothetical simple undirected graph on 3250 vertices whose adjacency matrix A has row sums 57. Fix a pentagon C. Write R for its external neighbours and F for the remaining far vertices. A set and its indicator share a symbol.

    A²+A=56I+J ,    AC=2C+R ,    AR=50C−3R+5 .

The first identity uses the all-ones matrix J. It excludes triangles and quadrangles and gives unique common neighbours for nonadjacent distinct vertices. Thus R falls into five groups of 55 by their neighbours on C. The remaining identities give degree two within R and five rim neighbours at every far vertex.

Each far vertex has a unique two-step path to each cycle vertex, so the five positions come from different groups. There are 2970 far vertices. Balance means eleven points per colour in each group.

## 03   The two kinds of rows

Use i for an old colour and j for a new one. Write Wᵢ and W′ⱼ for their rim classes and Uᵢⱼ for their intersection. Assign a far vertex to Pᵢ if all five positions have old colour i. Define the new blocks similarly. The old monochromatic vertices form a disjoint union of their colour blocks.

    vᵢⱼ=|Uᵢⱼ|/5 ,     uᵢⱼ(x)=|N(x) ∩ Uᵢⱼ|    (x ∈ F) .

With i fixed, v is a width row of sum eleven. Each far vertex x gives another five-tuple u, recording how its positions of colour i are distributed among new colours. Its sum r lies between zero and five. Set all these counts to zero off F.

A width row splits if it has no entry eleven. If all five rows split, every column splits. The number of positive entries may be smaller than five, so splitting alone does not imply full support.

## 04   Capacities of stable subsets

Constancy along rim edges makes every rim class a union of components in the induced rim graph. We call such sets stable. Intersections and unions remain stable. A stable set of size 5m meets every group in exactly m points.

To prove this assertion, initially allow m to be rational. Write cᵢ for group sizes. Every selected rim vertex has two selected rim neighbours and every unselected one has none. Evaluating the graph identity on the pentagon gives

    3cᵢ+cᵢ₋₁+cᵢ₊₁=5m .

Subtracting the constant solution shows that three times the largest absolute deviation is at most twice that deviation. Thus m is integral. For t selected neighbours of a far vertex, their closed rim neighbourhoods have size three and cannot intersect without producing a triangle or quadrangle. Hence

    3t ≤ 5m .

## 05   Falling factorials and losses

Put φ(t)=t(t−1). For a stable set U let t count its neighbours at far vertices. Count 54 far neighbours per rim point and separate the squared norm of AU over cycle, rim and far vertices. This gives

    Σ t=270m ,     Σ φ(t)=20φ(m) .

More explicitly the full squared norm is 270m+25m², with 5m² on the cycle and 20m on the rim. Subtracting separate identities from that of a disjoint union gives cross moment 20mn for two stable sets of widths m,n.

Set f(5)=0 and otherwise use f=φ. With m=11, deduct twenty ordered pairs per monochromatic vertex to obtain the loss identity.

    δᵢ=110−|Pᵢ|=Σ f(r)/20 ,      D=Σ δᵢ=550−M .

Thus each deficit is nonnegative and D+D′=1100−M−M′.

## 06   Reassigning the cost of a repetition

A cell multiplicity of five means both assignments are monochromatic in that cell. We omit its repetitions. Otherwise each ordered repetition in a cell receives a coefficient λ determined by the width.

       vⱼ   0   1   2   3   4–11

       λ   6   6   5   15   6

The coefficients at widths zero and one are immaterial since repetitions there are impossible. Let p indicate membership in Pᵢ. Define a directed charge and its total Kᵢ over the far vertices.

    Gᵢ(x) = 6f(r) + (2p−1) Σⱼ λ(vⱼ) f(uⱼ) ,      Kᵢ = Σₓ Gᵢ(x) .

Gᵢ can be negative at an individual vertex. A double in a width-three cell with no other positions of its old colour costs 12−30=−18. Nonnegativity at each vertex would be too strong. The row bound comes from fixed moments.

## 07   A budget for the entire graph

Interchange the assignments. The old uᵢⱼ equals the reversed u′ⱼᵢ, and the widths agree. Let q indicate membership in P′ⱼ at this vertex. The two adjustments at the cell sum to

    2(p+q−1) λ(vᵢⱼ) f(uᵢⱼ) .

When precisely one indicator is one, this is zero. When neither block contains the vertex, it is nonpositive. When both contain it the cell multiplicity is five, again giving zero. All adjustments combined are therefore nonpositive.

    Σᵢ Kᵢ + Σⱼ K′ⱼ ≤ 6·20(D+D′) .

The adjustment consults only the cell and monochromatic status on its own side. In particular, when both assignments are mixed and an old class meets several new ones, all six units of its initial fee remain in the calculation before adjustment. This recovers part of the budget left unused in the earlier directed estimate.

## 08   Selecting a group of cells by width

Fix a split width row v. Let k count its cells of width exactly three. At most three can occur. If k is positive select all of them. Otherwise select one largest cell. In the latter case its width is at least four because five cells of width at most two hold only ten units.

Call the selected indices H and the rest L. The two numerical columns below pair observables at a far vertex with the corresponding width data.

          u   v

       H   t=Σᴴ uⱼ   m=Σᴴ vⱼ

       L   l=Σᴸ uⱼ   d=Σᴸ vⱼ

       H pairs   e=Σᴴ φ(uⱼ)   E=Σᴴ φ(vⱼ)

       L pairs   b=Σᴸ φ(uⱼ)   B=Σᴸ φ(vⱼ)

       vⱼ=2   c=Σ φ(uⱼ)   2n

Here n counts width-two cells. The last sum uses only cells of the indicated width. B denotes the internal moment of the residual group in this table, independently of the indicator used for monochromatic vertices in the formal library.

## 09   Exact moments survive grouping

Cells selected in H are disjoint and stable. Their union is stable of width m. The remaining cells form a stable set of width d=11−m. By Section 5,

    Σ φ(t)=20φ(m) ,    Σ φ(l)=20φ(d) ,    Σ tl=20md .

    Σ e=20E ,         Σ b=20B ,          Σ c=40n .

The first line groups before taking falling factorials. The second takes falling factorials before grouping. The difference records products between distinct cells. In particular φ(t)=e for a single selected cell. Substitution need not be valid for a larger group.

Any linear combination of the six quantities has a known sum. A pointwise minorant of Gᵢ in this span therefore removes the need to know actual type frequencies. The combination may vary from row to row provided the cell coefficient itself remains consistent on transposition.

## 10   Pointwise feasibility

At each far vertex t and l are nonnegative integers with t+l=r≤5. Both internal factorial sums are nonnegative and can only increase upon merging. No selected cell has width two, so c comes entirely from the residual group.

    0≤e≤φ(t) ,        0≤c≤b≤φ(l) .

Let a count selected cells, one when k=0 and k otherwise. The integer inequality φ(u)≥2(u−1), summed over selected cells, gives

    e ≥ 2(t−a) .

A selected cell still contributes to a when it is empty at this vertex. There is one additional restriction. If the unique selected cell has width ten, the complement has width one and l≤1. Only this case triggers a larger cross coefficient.

## 11   Three cases for the directed charge

Before deleting multiplicity five from cell fees define the untruncated amount P. When k=0, even a large t is in a cell whose width differs from three.

    P = 6(e+b) + 9e·1[k>0] − c .

If r<5 every cell count is below five and the fee is 6φ(r)−P. When r=5 and the new side is mixed, all positions belong to this old colour. The cell distribution is precisely the new colour distribution and the fee equals P.

If r=5 and the new side is monochromatic, one cell holds all five positions and all others are empty. Truncation makes the fee zero. Necessarily e+b=20 and c=0 because a width-two cell admits at most three positions.

A valid lower bound must thus cover ordinary rows, singly monochromatic rows and jointly monochromatic rows separately. An untruncated quadratic fee would overcharge the last type.

## 12   The coefficient table

Define T as the dot product of a row of the following table with the six observables of Section 9. For k=0 use the first line unless the maximum is ten, in which case use the second.

       k   φ(t)   tl   φ(l)   e   b   c

       0   0   3   −1   0   1   1

       0, m=10   0   6   −1   0   1   1

       1   6   12   −4   −15   4   1

       2   6   7   −9   −15   4   1

       3   6   −3   −9   −15   4   1

> **Pointwise inequality. For every split row and every far vertex the selected group and the table give T≤Gᵢ.**

The coefficient of c is always one. It cancels the width-two correction on ordinary rows. As k increases a given t spreads over more cells, reducing the guaranteed e. The cross coefficient falls from twelve to seven and then to minus three to accommodate this change.

## 13   Proof for ordinary rows

Suppose r<5. Start with k>0 and denote the cross coefficient by A and that of φ(l) by −B. Expand φ(t+l) and subtract the two expressions.

    Gᵢ−T = (12−A)tl + (6+B)φ(l) − 10b .

Since A≤12, B≥4 and φ(l)≥b, the difference is nonnegative. At k=1, A=12 and B=4, leaving exactly 10[φ(l)−b]. It charges only pairs from distinct residual cells.

For k=0 write A for the cross coefficient, either three or six.

    Gᵢ−T = 6[φ(t)−e] + (12−A)tl + 7[φ(l)−b] .

All three terms are nonnegative. The derivation applies even when this vertex has negative Gᵢ. No global averaging is used to compensate for a failure of the pointwise inequality.

## 14   Proof for one monochromatic side

Here r=5 so l=5−t. For positive k the inequality T≤P is equivalent to the following, with A,B as above.

    6φ(t)+Atl−Bφ(l) ≤ 30e+2(b−c) .

The right side is at least 60 max(t−k,0). The table gives this lower bound minus the left side.

       k / t   0   1   2   3   4   5

       1   80   0   0   20   60   120

       2   180   80   0   0   20   60

       3   180   120   60   0   0   0

For k=0 it suffices that Atl−φ(l)≤6e, since b≥c. At A=3 the left sides for t from zero to five are −20, 0, 12, 16, 12 and 0. Use e≥2 max(t−1,0). At A=6 the cap leaves t four or five, giving 24 or zero, both admissible.

## 15   Proof for joint monochromaticity

If both sides are monochromatic then Gᵢ=0. All five positions are in one cell. Thus (t,l) is either (5,0) or (0,5). In the first case e=20 and in the second b=20. In both cases c=0.

       k   T(5,0)   T(0,5)

       0   0   0

       1   −180   0

       2   −180   −100

       3   −180   −100

All entries are nonpositive. Keeping an impossible entry allowed by the table causes no harm to the pointwise proof. More importantly, if all widths are at most three, any cell containing five positions must have width three and therefore belongs to H.

In this situation each joint monochromatic vertex adds 180 to the slack of an old colour. We will derive a smaller upper bound for the entire available slack.

## 16   Passing from observations to widths

Replace the six inputs of T by φ(m), md, φ(d), E, B and 2n in that order. Denote the resulting value by V. Section 9 gives

    Kᵢ ≥ Σₓ T(x) = 20V .

In particular V depends only on the width row. At positive k we have m=3k, d=11−3k and E=6k. Substitution gives

       k   m   d   V

       1   3   8   10+4B+2n

       2   6   5   30+4B+2n

       3   9   2   90+4B+2n

When k=0 the selected maximum is m. Use A equal to six at m=10 and three otherwise.

    V = Amd − φ(d) + B + 2n .

The remaining goal is V≥50. This uses the number of residual cells, their total width and the number of twos. Nonnegativity of B alone falls short in the first two cases.

## 17   Two integer estimates for the residual group

Every residual width s differs from three. Write ε(s) for the indicator of s=2. For nonnegative integers other than three,

    4φ(s)+2ε(s) ≥ 10(s−1) ,

    φ(s)+2ε(s) ≥ 4(s−1) .

Check zero, one and two directly. For s≥4 factor out s−1 and use 4s≥10 and s≥4 respectively. The second inequality is false at s=3, where the sides are six and eight. All threes must be removed before applying it to the residual group.

The first inequality has slack ten at zero and at least eighteen from four onward. This detects departures from widths one and two without splitting all larger widths into individual cases.

## 18   Width rows containing threes

Suppose k≥1. There are 5−k residual cells of total width 11−3k. Summing the first inequality of Section 17 over them gives

    4B+2n ≥ 10[(11−3k)−(5−k)] = 10(6−2k) .

This adds forty at k=1 and twenty at k=2. Combining with Section 16 gives fifty in both cases. At k=3 the constant term alone is ninety.

If any width is zero or at least four, it is in the residual group and adds at least ten more. Thus a row containing three and such an exceptional cell has V≥60.

The limiting cases can be recovered directly. With k=1 four residual cells have total eight. If they are ones or twos they must all be twos. At k=2 three cells total five, forcing one, two and two. Both profiles give V=50 exactly.

## 19   Width rows without threes

Let k=0. The maximum m is between four and ten. There are four residual cells and no threes. Section 17 gives B+2n≥4(7−m) by its second estimate. Keep also the trivial nonnegative bound.

       m   d   Amd−φ(d)   max(0,4(7−m))   V ≥

       4   7   42   12   54

       5   6   60   8   68

       6   5   70   4   74

       7   4   72   0   72

       8   3   66   0   66

       9   2   52   0   52

       10   1   60   0   60

All split rows now satisfy Kᵢ≥1000. The row with maximum nine gives only 1040 here. We strengthen it below to analyze equality.

The last row uses l≤1. Employing cross coefficient six for every row without this cap could invalidate the case t=2 and l=3 in Section 14.

## 20   The full splitting theorem

> **If every row splits, then D+D′≥84, equivalently M+M′≤1016.**

Proof. Full splitting holds also for the reverse matrix. Each of the ten directed rows contributes at least 1000. Combine with the budget of Section 7.

    10000 ≤ Σ Kᵢ+Σ K′ⱼ ≤ 120(D+D′) .

Division by 120 gives eighty-three and one third. The sum of deficits is an integer, so it is at least eighty-four. Round only after combining both directions. A directed fee need not be divisible by 120, so row-wise rounding would lack justification.

A total of at least 1017 therefore guarantees an intact row and a pair of matching colour classes. This only guarantees one class. Further reasoning is needed to match the remaining four.

## 21   Removing the shared-class assumption

> **For admissible assignments at the same pentagon, M+M′≥1021 yields a unique permutation matching all rim classes and monochromatic blocks, with M=M′.**

The previous section supplies a shared class. Apply the shared-class theorem of study 607. To make the dependency clear, that proof treats two split rows through a closed square, eliminates width ten in the three-row case and applies a support bound in the four-row case.

First, lower bounds of 510 and 511 on the two sides force equal counts. In particular two counts of at least 511 imply equivalence. Second, any pair of assignments with unequal counts totals at most 1020.

At 510 on both sides the total is exactly 1020. Section 20 guarantees a shared class in that situation. The sufficient condition for complete agreement is not asserted to be necessary.

## 22   The special role of width nine

Under full splitting and a total of at least 1016 the available budget is at most 10080. Each directed row costs at most 1080 and the total excess over ten copies of 1000 is at most eighty. We seek at least 1080 for any row with a zero or a large cell.

Section 18 already gives 1200 for a row with threes and an exceptional cell. Without threes, Section 19 gives 1080 unless the maximum is nine. A nine leaves residual width two, hence support at most three.

Recall the uniform schedule of study 606. For r<5 it charges twenty times the ordered cross-cell count. For r=5 it charges forty times the within-cell repetitions after omitting fives. Plain606.row gives 11000 for a split row of support at most three and maximum at most nine.

## 23   Eliminating exceptional cells in pairs

In a row without threes all coefficients lie between five and six. At an ordinary vertex our fee is at least six times the cross-cell repetitions because at most six times the internal repetitions are deducted. At a singly monochromatic vertex it is at least five times the internal repetitions of that old block. Jointly monochromatic vertices cost zero under both schedules.

The previous charge is thus at most ten times the present charge. A row of maximum nine has lower bound 1100, sufficient for the last case.

    vᵢⱼ=0 ∨ vᵢⱼ≥4  ⇒  Kᵢ ≥1080 ,   K′ⱼ ≥1080 .

The same cell appears once in its old row and once in its new row. These two directed rows force a total charge at least 10160, exceeding 10080. Thus full splitting at total 1016 permits only widths one to three.

## 24   Margins of the critical matrix

Let k count threes in a critical row. Five cells of total eleven need at least one three. Section 18 gives a fee of at least 1800 for three threes, leaving k equal to one or two. If a and n count ones and twos, elimination gives

    a+n+k=5 ,     a+2n+3k=11 ,      a=k−1 ,     n=6−2k .

       k   a   n   v

       1   0   4   2,2,2,2,3

       2   1   2   1,2,2,3,3

The transpose satisfies the same classification. The numbers of rows and columns of the second type coincide and equal the total number of ones. If that number is s, there are 5+s cells of width three and 20−2s of width two.

Each row and column contains at most one unit cell, so the ones occupy distinct rows and columns. Even when s=0 and relabelling fixes the matrix as 2J+I, actual adjacency remains undetermined.

## 25   Disjointness of monochromatic sets

Fix H in each row as in Section 8. Put σᵢ(x)=Gᵢ(x)−T(x), which is pointwise nonnegative. Since Kᵢ≤1080 and 20V≥1000,

    0 ≤ σᵢ(x) ≤ Σᵧ σᵢ(y) = Kᵢ−20V ≤ 80 .

If a far vertex x belongs to Pᵢ and P′ⱼ, all five positions lie in Uᵢⱼ. The height cap requires width at least three. Section 23 limits the width to three, so this cell must be selected.

Section 15 gives σᵢ(x)=180, a contradiction. Thus every pair of monochromatic blocks has empty intersection. Consequently exactly 1954 of the 2970 far vertices are mixed in both assignments, since the two disjoint monochromatic sets total 1016.

## 26   Using the result in reverse

One far vertex monochromatic on both sides, together with M+M′≥1016, guarantees a fully matching rim class. For a larger total apply Section 20 directly. At exactly 1016 the absence of such a class would force full splitting, contradicting Section 25.

The implication does not require the two monochromatic labels to have the same name. Testing for a common far vertex can serve as a preliminary filter before constructing a relabelling.

Nor does the argument identify the matching class with the old label at the common vertex. The contradiction guarantees an eleven somewhere. It gives no prescription for its row or column.

## 27   How high can a row bound go?

All main results so far follow from inequalities on the graph. We next investigate the method's limitations. For a fixed width row v enumerate possible observation rows u. Keep all first and second moments and the individual height caps. Allow nonnegative rational masses on the types.

    Σ Xᵤ = 2970 ,    Σ Xᵤuⱼ = 270vⱼ .

    Σ Xᵤφ(uⱼ) = 20φ(vⱼ) ,      Σ Xᵤuⱼuₖ=20vⱼvₖ    (j≠k) .

At width three impose also at most three rows of multiplicity five. This bound comes from the packing equality argument of study 603 and was re-established for the present assumptions in Free604.atThree of study 604.

An actual assignment gives a feasible point. The converse can fail because the model does not specify how the five old rows coexist at one vertex or enforce every matching constraint of the reverse rows.

## 28   Removing zero and singleton types

The charge vanishes at r=0 or r=1. These types also contribute no second moment. Enumerate only 2≤r≤5 and relax first moments to upper bounds. A candidate satisfying the bounds and all second moments can be completed as follows.

    X(eⱼ) = 270vⱼ − Σᵤ Xᵤuⱼ .

Here eⱼ is the singleton at j. Assign the remaining mass to the zero type. The total nonzero mass after completion equals

    2970 − Σᵤ Xᵤ(r−1) ≤ 2970 .

Positive singleton mass can occur only at positive widths and hence respects the cap. Removing these types does not change the optima. A future objective that charges singletons would require a fresh argument.

## 29   Seven types up to permutation

Let v=(2,2,2,2,3). For each representative use all distinct permutations of the first four coordinates and divide the stated mass uniformly among them. The final coordinate always corresponds to width three.

       u   X   r   6f(r)   X·6f(r)

       00002   30   2   12   360

       00011   40/3   2   12   160

       00020   30   2   12   360

       00030   10/3   3   36   120

       00122   30   5   0   0

       00131   10/3   5   0   0

       11111   205/3   5   0   0

Internal ordered repetitions across the four width-two cells total 160. Their ordered products between distinct cells total 960. The one-direction cross products with the last cell sum to 480. The last cell contributes 120 internal ordered repetitions.

Symmetrization restores every labelled second moment. All multiplicities are at most three. After Section 28 completes the first moments the basic fee is 1000.

## 30   An upper limit on cell pricing

Allow separate prices for doubles, triples and quadruples, even depending on the column. Add the price for an old monochromatic row and subtract it otherwise. Zeros, singletons and joint fives are free. The distribution in Section 29 has zero total adjustment for every such choice.

In the last column the doubles of 00002 and 00122 each have mass thirty with opposite signs. In the first four columns the doubles of 00020 cancel those of 00122. The triples of 00030 cancel those of 00131. Averaging makes each cancellation valid in each labelled column.

> **In the rational model of Section 27 no prices of this form can guarantee a minimum above 1000 across all split rows. The schedule of Section 6 attains that upper limit.**

This is optimality for the row method. The distribution may be far from realizable in a graph and establishes no sharpness claim for the graph bound 1016.

## 31   Which prices do perturbations force?

Assume equal prices at equal widths and multiplicities. Write A for a double at width two, B for a double at width three and C for a triple at width two. Prices here include the falling factorial factor.

In the order of the seven rows of Section 29 add or subtract one twelfth of one column below from the masses. All resulting masses stay positive.

       u   ΔA   ΔB   ΔC

       00002   0   −6   0

       00011   −4   −24   −12

       00020   −12   6   0

       00030   2   −2   −6

       00122   0   6   0

       00131   2   −2   6

       11111   −1   −1   −3

All columns preserve the four second moments of Section 29. With positive sign the indicated net price count increases by one and the other two stay fixed. Basic fees fall by ten, thirty and thirty respectively. Negative signs reverse the changes.

## 32   Necessary prices at optimality

Suppose a schedule guarantees at least 1000 for all allowed rational row distributions. The two feasible costs given by the first perturbation are

    1000 + (A−10) ,        1000 − (A−10) .

Both must be at least 1000, which forces A=10. The next columns force B=C=30. For prices proportional to φ(u) these are A=2λ(2), B=2λ(3) and C=6λ(2). Thus one needs

    λ(2)=5 ,       λ(3)=15 .

This argument cannot determine prices at width four and above because the seven-type example contains no such cells. Some coefficients are forced by local optimality. Others need only maintain compatibility across profiles.

For example, raising all prices at widths at least four to nine preserves both necessary prices. The first appendix profile shows that a whole split row can then have negative cost.

## 33   Four schedules compared

Each column below gives one schedule. The last line is the least rational optimum among 36 split profiles. Widths zero and one cannot create repetitions.

       λ   A   B   C   D

       2   5   6   5   5

       3   15   6   15   12

       ≥4   6   6   9   6

       min K   1000   480   −3000   880

Schedule B prices all repetitions equally. It matches A on a row of maximum ten but falls to 480 on the uniform profile. Schedule C assigns too much to large cells, allowing ordinary deductions to exceed the additional charges on monochromatic rows.

Reducing the width-three coefficient from fifteen to twelve in D raises the optimum at 12233 to 1120 but lowers it at 22223 to 880. Improvement on one profile alone can mislead a search for a uniform bound.

## 34   Support restrictions

With h split rows, only h split columns can contain their positive entries. Minimize the rational optima for A subject to that support bound. Intact rows contribute zero since their sole positive cell has coefficient six and count r.

       h   min K   2h min K   D+D′ ≥

       2   2400   9600   80

       3   2400   14400   120

       4   1800   14400   120

       5   1000   10000   84

The stronger three- and four-row bounds here use the profile certificates in the appendix. The two-row bound eighty and the five-row bound eighty-four have separate formal proofs. In particular the worst profiles at three or four need not be simultaneously realizable across all margins.

With the three unchanged colours retained as in the rational computation of study 607, the two-row entry improves to ninety-seven. Combining both supplements therefore forces complete agreement above 1016.

## 35   Reading the appendix

Each profile is sorted. Other orders follow by relabelling. The checker generates these integer profiles and checks primal masses and a dual vector for each schedule. Equalities are upper triangular second moments in lexicographic order, omitting coordinates identically zero. The upper bounds follow column by column, first the five-count bound at width three if applicable, then the first moment for each positive width.

Multipliers on upper bounds must be nonpositive. Every type's dual combination is at most its objective cost, each primal solution satisfies all constraints, and both objectives agree exactly. The optima in the appendix are therefore independent of floating point tolerance.

The second table separates the initial charge from the three net repetition totals. Multiply by the respective coefficients and add back the initial charge to recover the first table.

## 36   Proof coverage and limits

Ledger608 provides the two-direction budget. Mask608 and Moment608 handle selected sets on the original graph. Cone608, Select608 and Charge608 check the pointwise charge, admissible grouping and row bound. Strict608 and Contact608 address critical profiles and separated blocks. See comparison, shared and extreme in P608.

Run sh replay.sh with Lean 4.19.0. Sections 27 through 35 use separate rational certificates. Run python check.py to check duals.json and the seven-orbit perturbations. Run node verify608.js to regenerate the certificates.

The critical assignments are not shown to be realizable. Even fixing all 25 widths leaves actual neighbourhoods to arrange at 2970 vertices. Compatibility across pentagons and the degree-57 existence question are beyond these conclusions.

## Appendix 01　0 · 0 · 0 · 1 · 10

    k = 0   m = 10   d = 1   B = 0   n = 0   20V = 1200

### Costs and tight types

       λ   K   N   T   P

       A   2400   8   7   2

       B   2400   8   7   2

       C   -3000   8   6   2

       D   2400   8   7   2

### Base cost and signed repetitions

       λ   C   W₂   W₃   W₄

       A   13200   0   0   -1800

       B   13200   0   0   -1800

       C   13200   0   0   -1800

       D   13200   0   0   -1800

### A · Positive masses

00002=900     00011=200

### A · Nonzero dual coefficients

M34=12

## Appendix 02　0 · 0 · 0 · 2 · 9

    k = 0   m = 9   d = 2   B = 2   n = 1   20V = 1120

### Costs and tight types

       λ   K   N   T   P

       A   3800   15   8   3

       B   3840   15   8   3

       C   -120   15   7   3

       D   3800   15   8   3

### Base cost and signed repetitions

       λ   C   W₂   W₃   W₄

       A   10800   40   0   -1200

       B   10800   40   0   -1200

       C   12400   40   0   -4240/3

       D   10800   40   0   -1200

### A · Positive masses

00002=660     00011=240     00023=20

### A · Nonzero dual coefficients

M33=-13     M34=12

## Appendix 03　0 · 0 · 0 · 3 · 8

    k = 1   m = 3   d = 8   B = 56   n = 0   20V = 4680

### Costs and tight types

       λ   K   N   T   P

       A   4680   18   13   3

       B   4320   18   8   3

       C   1320   18   12   3

       D   5040   18   14   3

### Base cost and signed repetitions

       λ   C   W₂   W₃   W₄

       A   13200   0   -120   -1120

       B   6000   0   120   -400

       C   13200   0   -120   -1120

       D   13200   0   -120   -1120

### A · Positive masses

00002=560     00011=480     00020=60

### A · Nonzero dual coefficients

M33=-9     M34=12

## Appendix 04　0 · 0 · 0 · 4 · 7

    k = 0   m = 7   d = 4   B = 12   n = 0   20V = 1680

### Costs and tight types

       λ   K   N   T   P

       A   4480   18   10   3

       B   4480   18   10   3

       C   3480   18   12   3

       D   4480   18   10   3

### Base cost and signed repetitions

       λ   C   W₂   W₃   W₄

       A   2000   0   0   1240/3

       B   2000   0   0   1240/3

       C   13200   0   0   -1080

       D   2000   0   0   1240/3

### A · Positive masses

00002=140     00020=80/3     00023=280/3

### A · Nonzero dual coefficients

M34=8

## Appendix 05　0 · 0 · 0 · 5 · 6

    k = 0   m = 6   d = 5   B = 20   n = 0   20V = 1800

### Costs and tight types

       λ   K   N   T   P

       A   4800   18   10   2

       B   4800   18   10   2

       C   4200   18   12   3

       D   4800   18   10   2

### Base cost and signed repetitions

       λ   C   W₂   W₃   W₄

       A   1200   0   0   600

       B   1200   0   0   600

       C   13200   0   0   -1000

       D   1200   0   0   600

### A · Positive masses

00020=100     00023=100

### A · Nonzero dual coefficients

M34=8

## Appendix 06　0 · 0 · 1 · 1 · 9

    k = 0   m = 9   d = 2   B = 0   n = 0   20V = 1040

### Costs and tight types

       λ   K   N   T   P

       A   3600   16   11   4

       B   3600   16   11   4

       C   0   16   10   4

       D   3600   16   11   4

### Base cost and signed repetitions

       λ   C   W₂   W₃   W₄

       A   10800   0   0   -1200

       B   10800   0   0   -1200

       C   10800   0   0   -1200

       D   10800   0   0   -1200

### A · Positive masses

00002=660     00011=120     00101=120     00113=20

### A · Nonzero dual coefficients

M23=-36     M24=12     M34=12

## Appendix 07　0 · 0 · 1 · 2 · 8

    k = 0   m = 8   d = 3   B = 2   n = 1   20V = 1400

### Costs and tight types

       λ   K   N   T   P

       A   3800   28   12   5

       B   3840   28   12   5

       C   1640   28   11   4

       D   3800   28   12   5

### Base cost and signed repetitions

       λ   C   W₂   W₃   W₄

       A   6000   40   0   -400

       B   6000   40   0   -400

       C   10800   40   0   -1040

       D   6000   40   0   -400

### A · Positive masses

00002=380     00011=80     00023=20     00101=40     00113=40

### A · Nonzero dual coefficients

M23=-36     M24=12     M33=-13     M34=12

## Appendix 08　0 · 0 · 1 · 3 · 7

    k = 1   m = 3   d = 8   B = 42   n = 0   20V = 3560

### Costs and tight types

       λ   K   N   T   P

       A   4080   32   15   5

       B   3760   32   12   5

       C   3120   32   17   5

       D   4320   32   16   5

### Base cost and signed repetitions

       λ   C   W₂   W₃   W₄

       A   7200   0   -80   -320

       B   1920   0   320/3   200

       C   9600   0   0   -720

       D   7200   0   -80   -320

### A · Positive masses

00002=290     00011=260     00020=50     00113=40     00122=10

### A · Nonzero dual coefficients

M23=9     M24=-3     M33=-9     M34=12

## Appendix 09　0 · 0 · 1 · 4 · 6

    k = 0   m = 6   d = 5   B = 12   n = 0   20V = 1640

### Costs and tight types

       λ   K   N   T   P

       A   3840   32   12   5

       B   3840   32   12   5

       C   3720   32   16   5

       D   3840   32   12   5

### Base cost and signed repetitions

       λ   C   W₂   W₃   W₄

       A   1200   0   0   440

       B   1200   0   0   440

       C   8400   0   0   -520

       D   1200   0   0   440

### A · Positive masses

00002=60     00020=40     00023=50     00113=20     00122=30

### A · Nonzero dual coefficients

M23=-12     M24=8     M34=8

## Appendix 10　0 · 0 · 1 · 5 · 5

    k = 0   m = 5   d = 6   B = 20   n = 0   20V = 1600

### Costs and tight types

       λ   K   N   T   P

       A   3600   32   12   3

       B   3600   32   12   3

       C   3600   32   16   4

       D   3600   32   12   3

### Base cost and signed repetitions

       λ   C   W₂   W₃   W₄

       A   1200   0   0   400

       B   1200   0   0   400

       C   7200   0   0   -400

       D   1200   0   0   400

### A · Positive masses

00020=100     00023=50     00122=50

### A · Nonzero dual coefficients

M23=8     M24=-12     M34=8

## Appendix 11　0 · 0 · 2 · 2 · 7

    k = 0   m = 7   d = 4   B = 4   n = 2   20V = 1600

### Costs and tight types

       λ   K   N   T   P

       A   3440   44   11   4

       B   3520   44   15   5

       C   2680   44   13   5

       D   3440   44   11   4

### Base cost and signed repetitions

       λ   C   W₂   W₃   W₄

       A   2000   80   0   520/3

       B   2000   80/3   0   680/3

       C   8400   80   0   -680

       D   2000   80   0   520/3

### A · Positive masses

00002=500/3     00032=20/3     00113=80     00302=20/3

### A · Nonzero dual coefficients

M22=-1     M23=-12     M24=8     M33=-1     M34=8

## Appendix 12　0 · 0 · 2 · 3 · 6

    k = 1   m = 3   d = 8   B = 32   n = 1   20V = 2800

### Costs and tight types

       λ   K   N   T   P

       A   3440   48   16   6

       B   3360   48   17   6

       C   3560   48   18   6

       D   3560   48   17   6

### Base cost and signed repetitions

       λ   C   W₂   W₃   W₄

       A   3600   40   -40   40

       B   960   40   80   280

       C   6000   40   40   -360

       D   3600   40   -40   40

### A · Positive masses

00002=140     00011=120     00020=40     00113=40     00122=20     00212=20

### A · Nonzero dual coefficients

M22=-4     M23=9     M24=-3     M33=-9     M34=12

## Appendix 13　0 · 0 · 2 · 4 · 5

    k = 0   m = 5   d = 6   B = 14   n = 1   20V = 1520

### Costs and tight types

       λ   K   N   T   P

       A   2840   48   15   5

       B   2880   48   17   6

       C   3080   48   16   5

       D   2840   48   15   5

### Base cost and signed repetitions

       λ   C   W₂   W₃   W₄

       A   1200   40   0   240

       B   1200   -40/3   0   880/3

       C   3600   40   0   -80

       D   1200   40   0   240

### A · Positive masses

00002=60     00020=40     00023=20     00122=60     00212=20

### A · Nonzero dual coefficients

M22=1     M23=-10     M24=6     M34=8

## Appendix 14　0 · 0 · 3 · 3 · 5

    k = 2   m = 6   d = 5   B = 20   n = 0   20V = 2200

### Costs and tight types

       λ   K   N   T   P

       A   3000   52   15   6

       B   2640   52   19   5

       C   3840   52   24   5

       D   3120   52   19   6

### Base cost and signed repetitions

       λ   C   W₂   W₃   W₄

       A   1200   0   -40   400

       B   960   0   200   80

       C   2400   0   120   -40

       D   1200   0   -40   400

### A · Positive masses

00020=35     00110=30     00113=50     00122=25     00200=35     00212=25

### A · Nonzero dual coefficients

M22=-9     M23=12     M24=7     M33=-9     M34=7     M44=-3

## Appendix 15　0 · 0 · 3 · 4 · 4

    k = 1   m = 3   d = 8   B = 24   n = 0   20V = 2120

### Costs and tight types

       λ   K   N   T   P

       A   2760   52   26   6

       B   2400   52   15   6

       C   3240   52   24   6

       D   2640   52   14   6

### Base cost and signed repetitions

       λ   C   W₂   W₃   W₄

       A   3600   0   -120   160

       B   1200   0   40   160

       C   3600   0   -120   160

       D   1200   0   40   160

### A · Positive masses

00002=40     00020=40     00101=80     00110=80     00122=80     00200=60

### A · Nonzero dual coefficients

M22=-9     M23=12     M24=12     M34=-6

## Appendix 16　0 · 1 · 1 · 1 · 8

    k = 0   m = 8   d = 3   B = 0   n = 0   20V = 1320

### Costs and tight types

       λ   K   N   T   P

       A   3600   31   16   7

       B   3600   31   16   7

       C   1440   31   15   5

       D   3600   31   16   7

### Base cost and signed repetitions

       λ   C   W₂   W₃   W₄

       A   6000   0   0   -400

       B   6000   0   0   -400

       C   10800   0   0   -1040

       D   6000   0   0   -400

### A · Positive masses

00002=380     00011=40     00101=40     00113=20     01001=40     01013=20     01103=20

### A · Nonzero dual coefficients

M12=-36     M13=-36     M14=12     M23=-36     M24=12     M34=12

## Appendix 17　0 · 1 · 1 · 2 · 7

    k = 0   m = 7   d = 4   B = 2   n = 1   20V = 1520

### Costs and tight types

       λ   K   N   T   P

       A   3240   51   12   7

       B   3280   51   14   7

       C   2480   51   16   7

       D   3240   51   12   7

### Base cost and signed repetitions

       λ   C   W₂   W₃   W₄

       A   2000   40   0   520/3

       B   2000   40/3   0   200

       C   8400   40   0   -680

       D   2000   40   0   520/3

### A · Positive masses

00002=500/3     00023=10     00032=10/3     00113=30     01013=30     01103=10     01112=10

### A · Nonzero dual coefficients

M12=-12     M13=-12     M14=8     M23=-12     M24=8     M33=-1     M34=8

## Appendix 18　0 · 1 · 1 · 3 · 6

    k = 1   m = 3   d = 8   B = 30   n = 0   20V = 2600

### Costs and tight types

       λ   K   N   T   P

       A   3240   56   18   8

       B   3120   56   16   8

       C   3360   56   23   8

       D   3360   56   19   8

### Base cost and signed repetitions

       λ   C   W₂   W₃   W₄

       A   3600   0   -40   40

       B   960   0   80   280

       C   6000   0   40   -360

       D   3600   0   -40   40

### A · Positive masses

00002=140     00011=120     00020=40     00113=20     00122=10     01013=20     01022=10     01112=20

### A · Nonzero dual coefficients

M12=-18     M13=9     M14=-3     M23=9     M24=-3     M33=-9     M34=12

## Appendix 19　0 · 1 · 1 · 4 · 5

    k = 0   m = 5   d = 6   B = 12   n = 0   20V = 1440

### Costs and tight types

       λ   K   N   T   P

       A   2640   56   16   6

       B   2640   56   16   6

       C   2880   56   22   6

       D   2640   56   16   6

### Base cost and signed repetitions

       λ   C   W₂   W₃   W₄

       A   1200   0   0   240

       B   1200   0   0   240

       C   3600   0   0   -80

       D   1200   0   0   240

### A · Positive masses

00002=60     00020=40     00023=20     00122=30     01022=30     01112=20

### A · Nonzero dual coefficients

M12=8     M13=8     M14=-12     M23=-12     M24=8     M34=8

## Appendix 20　0 · 1 · 2 · 2 · 6

    k = 0   m = 6   d = 5   B = 4   n = 2   20V = 1560

### Costs and tight types

       λ   K   N   T   P

       A   2800   76   16   9

       B   2880   76   20   9

       C   2600   76   19   7

       D   2800   76   16   9

### Base cost and signed repetitions

       λ   C   W₂   W₃   W₄

       A   1200   80   0   200

       B   1200   40   0   240

       C   5200   80   0   -1000/3

       D   1200   80   0   200

### A · Positive masses

00002=100     00023=5     00032=5     00113=20     00203=5     00212=15     01013=10     01103=10     01112=30

### A · Nonzero dual coefficients

M12=-12     M13=-12     M14=8     M22=-1     M23=-12     M24=8     M33=-1     M34=8

## Appendix 21　0 · 1 · 2 · 3 · 5

    k = 1   m = 3   d = 8   B = 22   n = 1   20V = 2000

### Costs and tight types

       λ   K   N   T   P

       A   2360   81   19   7

       B   2160   81   24   8

       C   2240   81   24   7

       D   2360   81   20   7

### Base cost and signed repetitions

       λ   C   W₂   W₃   W₄

       A   2400   40   0   -40

       B   1200   -40/3   280/3   80

       C   2400   40   0   -40

       D   2400   40   0   -40

### A · Positive masses

00002=110     00011=60     00020=30     00122=20     00212=20     01022=10     01112=40

### A · Nonzero dual coefficients

M12=-18     M13=9     M14=-3     M22=-4     M23=9     M24=-3     M33=-9     M34=12

## Appendix 22　0 · 1 · 2 · 4 · 4

    k = 0   m = 4   d = 7   B = 14   n = 1   20V = 1160

### Costs and tight types

       λ   K   N   T   P

       A   1960   81   16   7

       B   1920   81   24   7

       C   2440   81   14   7

       D   1960   81   16   7

### Base cost and signed repetitions

       λ   C   W₂   W₃   W₄

       A   1200   -40   0   160

       B   1200   -40   0   160

       C   1200   -40   0   160

       D   1200   -40   0   160

### A · Positive masses

00002=40     00020=40     00122=50     00300=20/3     01022=10     01112=20     01121=20

### A · Nonzero dual coefficients

M12=8/3     M13=14/3     M14=-6     M22=1     M23=-6     M24=14/3     M34=20/3

## Appendix 23　0 · 1 · 3 · 3 · 4

    k = 2   m = 6   d = 5   B = 12   n = 0   20V = 1560

### Costs and tight types

       λ   K   N   T   P

       A   2040   86   18   9

       B   1830   86   18   9

       C   2520   86   20   9

       D   2160   86   22   9

### Base cost and signed repetitions

       λ   C   W₂   W₃   W₄

       A   1200   0   -40   240

       B   1050   0   60   70

       C   1200   0   40   80

       D   1200   0   -40   240

### A · Positive masses

00020=35     00110=30     00113=20     00122=15     00200=35     00212=15     01112=30     01121=10     01211=10

### A · Nonzero dual coefficients

M12=7     M13=7     M14=-18     M22=-9     M23=12     M24=7     M33=-9     M34=7     M44=-3

## Appendix 24　0 · 2 · 2 · 2 · 5

    k = 0   m = 5   d = 6   B = 6   n = 3   20V = 1440

### Costs and tight types

       λ   K   N   T   P

       A   1800   106   20   5

       B   1920   106   26   8

       C   1800   106   19   5

       D   1800   106   20   5

### Base cost and signed repetitions

       λ   C   W₂   W₃   W₄

       A   1200   120   0   0

       B   1200   -40   0   160

       C   1200   120   0   0

       D   1200   120   0   0

### A · Positive masses

00002=100     00032=20/3     00302=20/3     01112=80     03002=20/3

### A · Nonzero dual coefficients

M11=1     M12=-8     M13=-8     M14=6     M22=1     M23=-8     M24=6     M33=1     M34=6

## Appendix 25　0 · 2 · 2 · 3 · 4

    k = 1   m = 3   d = 8   B = 16   n = 2   20V = 1560

### Costs and tight types

       λ   K   N   T   P

       A   1800   111   23   8

       B   1440   111   36   8

       C   1800   111   22   8

       D   1760   111   19   8

### Base cost and signed repetitions

       λ   C   W₂   W₃   W₄

       A   2000   80   -40   0

       B   1200   -80   40   80

       C   2000   80   -40   0

       D   1200   -80   40   80

### A · Positive masses

00002=60     00011=200/3     00020=40     00221=10     00311=10/3     01112=60     02021=10     02111=10

### A · Nonzero dual coefficients

M11=1/2     M12=-9     M13=23/2     M14=-13/2     M22=1/2     M23=23/2     M24=-13/2     M33=-9     M34=12

## Appendix 26　0 · 2 · 3 · 3 · 3

    k = 3   m = 9   d = 2   B = 2   n = 1   20V = 2000

### Costs and tight types

       λ   K   N   T   P

       A   2000   116   38   10

       B   1350   116   20   10

       C   2000   116   38   10

       D   1820   116   16   10

### Base cost and signed repetitions

       λ   C   W₂   W₃   W₄

       A   3600   40   -120   0

       B   780   -40   135   0

       C   3600   40   -120   0

       D   900   40   60   0

### A · Positive masses

00002=40     00011=60     00020=40     00101=60     00110=60     00200=40     01112=20     01121=20     01211=20     02111=20

### A · Nonzero dual coefficients

M11=-4     M12=-3     M13=-3     M14=-3     M22=-9     M23=12     M24=12     M33=-9     M34=12     M44=-9

## Appendix 27　1 · 1 · 1 · 1 · 7

    k = 0   m = 7   d = 4   B = 0   n = 0   20V = 1440

### Costs and tight types

       λ   K   N   T   P

       A   3040   58   14   11

       B   3040   58   14   11

       C   2280   58   23   9

       D   3040   58   14   11

### Base cost and signed repetitions

       λ   C   W₂   W₃   W₄

       A   2000   0   0   520/3

       B   2000   0   0   520/3

       C   8400   0   0   -680

       D   2000   0   0   520/3

### A · Positive masses

00002=500/3     00113=40/3     01013=40/3     01103=40/3     01112=10/3     10013=40/3     10103=40/3     10112=10/3     11003=40/3     11012=10/3     11102=10/3

### A · Nonzero dual coefficients

M01=-12     M02=-12     M03=-12     M04=8     M12=-12     M13=-12     M14=8     M23=-12     M24=8     M34=8

## Appendix 28　1 · 1 · 1 · 2 · 6

    k = 0   m = 6   d = 5   B = 2   n = 1   20V = 1480

### Costs and tight types

       λ   K   N   T   P

       A   2600   90   19   10

       B   2640   90   21   10

       C   2400   90   23   9

       D   2600   90   19   10

### Base cost and signed repetitions

       λ   C   W₂   W₃   W₄

       A   1200   40   0   200

       B   1200   40   0   200

       C   5200   40   0   -1000/3

       D   1200   40   0   200

### A · Positive masses

00002=100     00113=10     00122=10     01013=20     01112=10     10013=10     10022=10     10103=10     11012=10     11102=10

### A · Nonzero dual coefficients

M01=-12     M02=-12     M03=-12     M04=8     M12=-12     M13=-12     M14=8     M23=-12     M24=8     M33=-1     M34=8

## Appendix 29　1 · 1 · 1 · 3 · 5

    k = 1   m = 3   d = 8   B = 20   n = 0   20V = 1800

### Costs and tight types

       λ   K   N   T   P

       A   2160   96   22   9

       B   1920   96   24   9

       C   2040   96   30   9

       D   2160   96   23   9

### Base cost and signed repetitions

       λ   C   W₂   W₃   W₄

       A   2400   0   0   -40

       B   1200   0   40   80

       C   2400   0   0   -40

       D   2400   0   0   -40

### A · Positive masses

00002=110     00011=60     00020=30     00122=10     01022=10     01112=20     10022=10     10112=20     11012=20

### A · Nonzero dual coefficients

M01=-18     M02=-18     M03=9     M04=-3     M12=-18     M13=9     M14=-3     M23=9     M24=-3     M33=-9     M34=12

## Appendix 30　1 · 1 · 1 · 4 · 4

    k = 0   m = 4   d = 7   B = 12   n = 0   20V = 1080

### Costs and tight types

       λ   K   N   T   P

       A   12960/7   96   18   12

       B   12960/7   96   18   12

       C   15840/7   96   16   12

       D   12960/7   96   18   12

### Base cost and signed repetitions

       λ   C   W₂   W₃   W₄

       A   7200/7   0   0   960/7

       B   7200/7   0   0   960/7

       C   7200/7   0   0   960/7

       D   7200/7   0   0   960/7

### A · Positive masses

00002=300/7     00020=300/7     00122=150/7     01022=150/7     01112=30/7     01121=30/7     10022=150/7     10112=30/7     10121=30/7     11012=30/7     11021=30/7     11111=80/7

### A · Nonzero dual coefficients

M01=-24/7     M02=-24/7     M03=6/7     M04=6/7     M12=-24/7     M13=6/7     M14=6/7     M23=6/7     M24=6/7     M34=36/7

## Appendix 31　1 · 1 · 2 · 2 · 5

    k = 0   m = 5   d = 6   B = 4   n = 2   20V = 1360

### Costs and tight types

       λ   K   N   T   P

       A   1600   128   28   7

       B   1680   128   32   10

       C   1600   128   26   9

       D   1600   128   28   7

### Base cost and signed repetitions

       λ   C   W₂   W₃   W₄

       A   1200   80   0   0

       B   1200   0   0   80

       C   1200   80   0   0

       D   1200   80   0   0

### A · Positive masses

00002=100     00212=20     01022=10     01112=20     10022=10     10112=20     11102=20

### A · Nonzero dual coefficients

M01=8     M02=-12     M03=-12     M04=8     M12=8     M13=8     M14=-12     M22=-1     M23=-12     M24=8     M33=-1     M34=8

## Appendix 32　1 · 1 · 2 · 3 · 4

    k = 1   m = 3   d = 8   B = 14   n = 1   20V = 1360

### Costs and tight types

       λ   K   N   T   P

       A   1600   134   25   9

       B   9600/7   134   20   13

       C   1600   134   24   9

       D   11080/7   134   19   13

### Base cost and signed repetitions

       λ   C   W₂   W₃   W₄

       A   2000   40   -40   0

       B   7200/7   -40   200/7   480/7

       C   2000   40   -40   0

       D   7200/7   -40   200/7   480/7

### A · Positive masses

00002=60     00011=200/3     00020=40     00221=10     00311=10/3     01112=30     10112=30     11021=10     11111=10

### A · Nonzero dual coefficients

M01=-9     M02=-9     M03=23/2     M04=-13/2     M12=-9     M13=23/2     M14=-13/2     M22=1/2     M23=23/2     M24=-13/2     M33=-9     M34=12

## Appendix 33　1 · 1 · 3 · 3 · 3

    k = 3   m = 9   d = 2   B = 0   n = 0   20V = 1800

### Costs and tight types

       λ   K   N   T   P

       A   1800   140   41   13

       B   1260   140   22   13

       C   1800   140   41   13

       D   1620   140   19   13

### Base cost and signed repetitions

       λ   C   W₂   W₃   W₄

       A   3600   0   -120   0

       B   600   0   110   0

       C   3600   0   -120   0

       D   900   0   60   0

### A · Positive masses

00002=40     00011=60     00020=40     00101=60     00110=60     00200=40     01112=10     01121=10     01211=10     10112=10     10121=10     10211=10     11111=20

### A · Nonzero dual coefficients

M01=-18     M02=-3     M03=-3     M04=-3     M12=-3     M13=-3     M14=-3     M22=-9     M23=12     M24=12     M33=-9     M34=12     M44=-9

## Appendix 34　1 · 2 · 2 · 2 · 4

    k = 0   m = 4   d = 7   B = 6   n = 3   20V = 1080

### Costs and tight types

       λ   K   N   T   P

       A   1080   172   34   9

       B   960   172   51   9

       C   1320   172   33   9

       D   1080   172   34   9

### Base cost and signed repetitions

       λ   C   W₂   W₃   W₄

       A   1200   -120   0   80

       B   1200   -120   0   80

       C   1200   -120   0   80

       D   1200   -120   0   80

### A · Positive masses

00002=40     00030=20/3     00300=20/3     01112=50     03000=20/3     10112=10     11012=10     11102=10     11111=20

### A · Nonzero dual coefficients

M01=-8     M02=-8     M03=4     M04=6     M11=1     M12=-8     M13=4     M14=6     M22=1     M23=4     M24=6     M33=1     M34=-6

## Appendix 35　1 · 2 · 2 · 3 · 3

    k = 2   m = 6   d = 5   B = 4   n = 2   20V = 1000

### Costs and tight types

       λ   K   N   T   P

       A   1000   178   29   12

       B   6240/7   178   22   14

       C   1000   178   29   12

       D   1120   178   29   12

### Base cost and signed repetitions

       λ   C   W₂   W₃   W₄

       A   1200   80   -40   0

       B   7200/7   -80   400/7   0

       C   1200   80   -40   0

       D   1200   80   -40   0

### A · Positive masses

00002=35     00011=30     00020=35     00212=5     00311=5     01112=10     01121=10     02021=5     02111=15     10121=10     11012=10     11111=30

### A · Nonzero dual coefficients

M01=-18     M02=-18     M03=7     M04=7     M11=-4     M12=-18     M13=7     M14=7     M22=-4     M23=7     M24=7     M33=-9     M34=12     M44=-9

## Appendix 36　2 · 2 · 2 · 2 · 3

    k = 1   m = 3   d = 8   B = 8   n = 4   20V = 1000

### Costs and tight types

       λ   K   N   T   P

       A   1000   222   86   10

       B   480   222   66   10

       C   1000   222   86   10

       D   880   222   43   10

### Base cost and signed repetitions

       λ   C   W₂   W₃   W₄

       A   3600   -160   -120   0

       B   1200   -160   40   0

       C   3600   -160   -120   0

       D   1200   -160   40   0

### A · Positive masses

00002=60     00011=40     00020=20     00101=40     00200=20     01001=40     02000=20     10001=40     11111=80     20000=20

### A · Nonzero dual coefficients

M00=1     M01=-8     M02=-8     M03=-8     M04=12     M11=1     M12=-8     M13=-8     M14=12     M22=1     M23=-8     M24=12     M33=1     M34=12     M44=-9
