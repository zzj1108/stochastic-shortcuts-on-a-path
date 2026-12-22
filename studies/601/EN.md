# 601　Rigidity at a fixed pentagon and a gap of twenty

Zijia Zhang　·　2026-12-23　·　Working paper, not peer reviewed. Directed by the author with research, proof and writing assistance from ChatGPT.

### Problem and main result

Mark a pentagon in a Moore graph of degree 57 and diameter two. Split the 55 exterior neighbours of each core vertex equally into five colours. Require edges within this rim to preserve colour. Each remaining vertex sees five rim points. Write M for the number seeing only one colour.

> **For two such colourings at the same pentagon, M≥536 and M′≥531 force both counts to equal 550. A unique permutation matches both rim classes and monochromatic blocks. There is no assumption on the intersection of the two unions.**

The key assertion is directional. Given one colouring at 550, project the second onto its five blocks. A split in even one block costs the second colouring at least twenty monochromatic vertices.

    M + M′ ≥ 1081    ⇒    M = M′ = 550

This also gives a symmetric sufficient test. We develop an integer algorithm to examine the loss, keeping arithmetic possibilities separate from realizable graphs.

## 1   Two questions and a proof plan

### From a set to a pair of colourings

Study 600 considered reconstruction. When each count reaches 536, the union indicators B and B′ obey a modular eigenvalue equation. Symmetric difference below 90 then forces equality by a modular support bound. A local intersection argument recovers the colours.

That argument left large distances open. We first ask whether the shared rim alone suffices even before comparing B and B′. We then ask for an upper bound on all inequivalent competitors when only the first colouring is saturated.

### Reading order

Sections 2 through 7 establish balance and moments for rim subsets. Sections 8 through 11 handle two saturated colourings and test an arithmetic boundary. Sections 12 through 19 let the second colouring have repeated colours and prove the gap. The remaining sections give computations, formal entry points and integer tables.

All deductions take place inside the hypothetical graph. No realization or nontrivial graph automorphism is assumed.

## 2   Parameters and pentagon coordinates

### Adjacency convention

Let A be a symmetric binary matrix of order 3250 with zero diagonal and row sum 57 satisfying the following equation. J is all ones and I is the identity. Sets double as indicator columns and brackets denote the usual inner product.

    A² + A = 56I + J

An adjacent pair has no common neighbour and a distinct nonadjacent pair has exactly one. This excludes triangles and quadrangles. Let C be a pentagon. An exterior vertex seeing two core points would give one of the forbidden cycles.

Each core point has two core neighbours and 55 exterior neighbours. The latter form a rim R of size 275. The remaining 2970 vertices form the far set F. The common neighbour of a far vertex and a given core point supplies exactly one rim neighbour in that group.

    AC = 2C+R ,     AR = 50C−3R+5 ,     AF = 52F+54R

The second identity follows from the first by the walk equation, and the third from C+R+F=1. Constants stand for constant columns.

## 3   Saturated colourings and the earlier threshold

### The precise local data

Let Wᵢ be rim colour i, Pᵢ the far vertices seeing only Wᵢ, and Q all remaining far vertices. Indices range over five labels. Write B for the union of the Pᵢ. On Q let fᵢ count neighbours of colour i and extend it by zero elsewhere.

    AWᵢ = 11C + 2Wᵢ + 5Pᵢ + fᵢ ,      Σᵢ fᵢ = 5Q

Each colour occupies 55 rim points. Study 593 proves from the local conditions that M=|B|≥536 forces every Pᵢ to have size 110 and fᵢ=Q. Call this saturated. Every Q point then sees all five colours once.

At saturation volume XIII gives APᵢ equal to ten on Wᵢ and zero on every other rim colour. A count in both directions checks 110·5=55·10.

Primes denote the second colouring. Fixing C determines R through AC. Conversely AR determines C, so either convention fixes the same boundary.

## 4   Stable subsets of the rim

Take a subset U of R. Call it stable when AU(x)=2U(x) at every rim point x. Each rim point has just two neighbours on the rim, so stability means U is a union of connected components of the induced rim graph.

Every preserved colour class is stable. Stable sets are closed under intersections, unions and relative complements. At a vertex in an intersection both rim neighbours lie in both sets. Outside it at least one set misses the centre and both of its rim neighbours.

### Balance is not automatic from set sizes

Balance of each individual colouring in the five groups alone says nothing about balance of the intersections. Two eleven-element sets may coincide in one group of 55 while being disjoint in another.

The walk equation gives a stronger result. Every stable set meets the five neighbourhood groups equally. This converts group intersections into global inner products without rounding.

## 5   A contraction on the core

Write u=|U| and h=C·AU, using pointwise multiplication. At a core point x split two-step walks according as the first step stays in the core or reaches the rim. A rim neighbour y contributes 2U(y), summing to 2h(x).

    A²U(x) = Ah(x)+2h(x) ,       Ah(x)+3h(x) = u

The second identity uses AU(x)=h(x) and U(x)=0. Put d=5h−uC. Since each core point has two core neighbours, substitution gives Ad(x)=−3d(x) on the core, with d vanishing elsewhere.

If |d|≤N then 3|d(x)|≤2N. Taking a point of maximal absolute value gives d=0. This includes u=0.

### An integral kernel proof

The formal proof starts at |d|≤275 and iterates the floor of 2N/3. The bound reaches zero in finitely many steps.

    275, 183, 122, 81, 54, 36, 24, 16, 10, 6, 4, 2, 1, 0

Reading h at any core point gives an integer m with u=5m and h=mC.

## 6   Two counts for one stable set

### Total far incidence

Let U be stable of size 5m. Set p=F·AU. The previous section splits its adjacency image into three disjoint parts.

    AU=mC+2U+p ,       Σp=57·5m−5m−10m=270m

The same total follows from the 54 far neighbours of each of the 5m rim points. The walk relation gives

    ‖AU‖² + ⟨U,AU⟩ = 56·5m + 25m²

The three squared terms are 5m², 20m and Σp², and the last inner product is 10m. Consequently

    Σp² = 250m+20m² ,     Σp(p−1) = 20m(m−1) .

The last identity counts ordered neighbour pairs. The factor twenty is the number of ordered choices of distinct positions among the five entries of a row.

For m=1, p is binary on far vertices. For a saturated class with m=11, exactly 110 vertices contribute twenty and all others contribute zero, giving 2200.

## 7   The intersection matrix

For two balanced colour-preserving colourings put Kᵢⱼ=Wᵢ∩W′ⱼ. Denote the size in any one rim group by aᵢⱼ. Stability and the core contraction make the choice of group immaterial.

    |Kᵢⱼ| = 5aᵢⱼ ,     Σⱼ aᵢⱼ = Σᵢ aᵢⱼ = 11

The sums refer to a fixed row and a fixed column respectively. Entries are integers between zero and eleven. Rows describe the splitting of old classes among new colours. Columns describe the assembly of new classes from old ones.

### What remains valid before saturation

These assertions require colour preservation along rim edges and eleven vertices per colour in each group. The same matrix exists even when many mixed rows in the second colouring repeat a colour.

A row with a single positive entry has an eleven, and its column has no other positive entry. Removing that row and column preserves all remaining line sums. Section 18 uses this observation to control how many colours can participate in a split.

## 8   Block intersections at double saturation

Assume both colourings are saturated. Fix i and j and abbreviate a=aᵢⱼ, K=Kᵢⱼ and T=Pᵢ∩P′ⱼ. Let p count the neighbours of a far point in K.

If p≥2 the point sees colour i twice in the first colouring and colour j twice in the second. Both repetitions exclude a rainbow row. The point therefore lies in both blocks and p=5. Conversely every point of T sees five members of the intersection.

    p(p−1)=20T ,          |T|=a(a−1)

The second equation follows by summing and cancelling twenty using section 6. It is an exact cell formula and includes unoccupied cells.

### How a small cell constrains a block

For example a=2 means ten common rim points support just two common monochromatic points. Their sets of five neighbours can share at most one point. Comparing set sizes alone would miss this quadratic relation.

## 9   One quadratic for an entire row

Let qᵢ count points of Pᵢ lying in Q′. Fix j and count edges between Pᵢ and W′ⱼ. On the rim only Wᵢ can supply an edge, with ten from each intersection vertex, for a total of 50aᵢⱼ.

From the Pᵢ side joint block points supply five, while points in other new blocks contribute zero. The remaining qᵢ rainbow points contribute once apiece.

    50aᵢⱼ = 5aᵢⱼ(aᵢⱼ−1) + qᵢ

    qᵢ = 5aᵢⱼ(11−aᵢⱼ)    (all j)

Crucially qᵢ does not depend on j. If positive, every cell lies between one and ten. The table lists the values for complementary roots.

       a   0,11   1,10   2,9   3,8   4,7   5,6

       q   0   50   90   120   140   150

Since qᵢ≤110, positive roots can only be 1, 2, 9 and 10. A nine or ten together with four other positive entries exceeds eleven. Five entries of size at most two total at most ten. Both options fail.

## 10   Recovering the unique permutation

Section 9 gives qᵢ=0 for every i, forcing every entry to be zero or eleven. Each row contains exactly one eleven. The column sums force the five occupied cells into distinct columns.

Let π(i) be the occupied column. The corresponding rim classes have 55 points in common and each has size 55. Thus they agree. The corresponding blocks intersect in 11·10=110 vertices, so the blocks also agree.

    Wᵢ = W′π(i) ,        Pᵢ = P′π(i) ,       B = B′

### A second verification route

The machine proof starts from qᵢ=0 and uses vanishing nonnegative summands to give containment of B in B′. Swapping the colourings gives equality. The lemma rigid from study 600 needs only equality of unions once the rim is shared.

Every class is nonempty and distinct classes of one colouring are disjoint. Two matching permutations would identify the same nonempty set with both images, forcing pointwise equality.

## 11   Arithmetic scope and a countermodel

Temporarily replace the colour multiplicity by k. If five positive integers vⱼ sum to k and vⱼ(k−vⱼ) is constant, any two entries x and y obey

    (x−y)(k−x−y)=0 .

There are three further positive entries for distinct positions, so x+y=k is impossible. All entries agree and five divides k. This immediately rules out a genuine split of a saturated row at k=11.

### An example at the array level

Use the 25 ordered pairs modulo five as symbols. A row indexed by x and nonzero vector b has entry x+tb at each of five positions t. Colour by the first coordinate or by the second. At each position five symbols have each colour and every row is monochromatic or rainbow in either colouring.

Distinct symbols at two positions determine the slope and intercept uniquely, yet every colour intersection has size one. The checker visits 600 rows and 6000 records of positions and symbols. This example concerns an array only. No Moore graph completion is asserted.

## 12   Allowing a deficient competitor

Fix a saturated reference, keep the same pentagon and allow the second colouring to satisfy only the local rules. Let f′ⱼ count colour j on Q′, zero elsewhere, and put δ′ⱼ=110−|P′ⱼ|. Volume XIII gives

    0≤f′ⱼ≤4 ,     Σ f′ⱼ(f′ⱼ−1)=20δ′ⱼ ,     Σⱼ δ′ⱼ=550−M′ .

Points of Pᵢ falling in Q′ need no longer see every colour once. Write tᵢⱼ=|Pᵢ∩P′ⱼ| and introduce two integers for each cell.

    eᵢⱼ = aᵢⱼ(aᵢⱼ−1) − tᵢⱼ ,     Lᵢⱼ = Σ(x∈Pᵢ) f′ⱼ(x)

The first records a shortfall relative to the double-saturation formula. The second counts occurrences of the new colour on mixed rows. Both observe only the blocks of the reference colouring.

The array example cautions against transferring a divisibility argument directly to unsaturated rows. The missing terms must be counted explicitly.

## 13   Allocating collisions to individual cells

Fix i and j, retaining K and p=F·AK. A far point outside Pᵢ sees at most one neighbour in Wᵢ, hence p(p−1)=0. Inside Pᵢ all five rim neighbours lie in Wᵢ, so p(x) counts all occurrences of the new colour j there.

On Pᵢ∩P′ⱼ we have p=5. On the other new monochromatic blocks it vanishes. On Pᵢ∩Q′ it equals f′ⱼ. The ordered pair count of section 6 yields

    20eᵢⱼ = Σ(x∈Pᵢ) f′ⱼ(x)(f′ⱼ(x)−1) .

This proves nonnegativity of eᵢⱼ and divisibility of the right side by twenty. As the Pᵢ are disjoint, a mixed point contributes to at most one old block for a given new colour.

    Σᵢ eᵢⱼ ≤ δ′ⱼ ,     ΣᵢΣⱼ eᵢⱼ ≤ 550−M′

The last step is an inequality. Repetitions can also occur on old rainbow points. Assuming equality would silently discard them.

## 14   An exact decomposition inside each block

Count between the rim and far vertices again. Of the 50aᵢⱼ edges from Pᵢ to W′ⱼ, exactly 5tᵢⱼ go to joint monochromatic points. Substituting the definition of e gives

    Lᵢⱼ = 5(aᵢⱼ(11−aᵢⱼ)+eᵢⱼ) .

Let dᵢ be the row sum of e and sᵢ the row sum of a(11−a). Each mixed vertex contributes five incidences. The resulting row formulas are

    qᵢ = sᵢ+dᵢ ,       sᵢ = 121−Σⱼ aᵢⱼ² .

### Why a broad split is restrictive

For the allocation (2,2,2,2,3) we have sᵢ=96. At least 96 of the 110 old monochromatic points become mixed. This need not cost 96 points globally because old rainbow points can become monochromatic.

The quantity dᵢ of section 13 cannot be cancelled by this reverse transfer. It will be the contribution charged to the global shortfall.

## 15   Three inequalities for a single colour

Put r=f′ⱼ(x) and u=Q′(x). On mixed rows r ranges from zero to four and elsewhere r=u=0. The pointwise inequalities are

    2r ≤ r(r−1)+2u ,      4r−r(r−1) ≤ 6u

    r(r−1) ≤ 3r .

On mixed rows the first is (r−1)(r−2)≥0. The second uses the maximum six of r(5−r). The last uses r≤4. Their slacks at u=1 are shown below.

       r   0   1   2   3   4

       I   2   0   0   2   6

       II   6   2   0   0   2

       III   0   3   4   3   0

Sum on Pᵢ and use a, e and q for the cell width, loss and row mixed count. Substitution from the previous two sections gives

    5a(11−a) ≤ q+5e ,     10a(11−a) ≤ 3q

    e ≤ 3a(11−a) .

If q=0, the second forces each cell to be zero or eleven. Conversely these extremes force every e to vanish by the third, and q=s+d gives q=0.

## 16   The largest cell and discrete dispersion

Call a row split when qᵢ>0. Write n for its number of occupied cells and m for its largest cell. The row sum gives nm≥11. By section 15 a split row has m at most ten.

### First dispersion estimate

For a positive integer a the product (a−2)(a−3) is nonnegative, so a(11−a)≤6a+6. At zero no additive six is needed. Summing gives

    s ≤ 66+6n .

Equality requires every occupied cell to be two or three. Relaxing a to a real number would allow values strictly between them. Integrality directly strengthens the estimate.

### Second dispersion estimate

Alternatively write a(11−a)=10a−a(a−1) and keep just the nonnegative subtraction from one largest cell. This gives

    s ≤ 110−m(m−1) .

The second estimate dominates when a cell nearly fills its row. At m=10 it gives s≤20 whereas the first at n=2 allows 78.

## 17   A local product bound

Apply the first two inequalities of section 15 to a largest cell and substitute e≤d and q=s+d. Put b=m(11−m). Rearranging gives

    6d ≥ 5b−s ,      3d ≥ 10b−3s .

Let U be the smaller dispersion bound. For each n let m run from the ceiling of 11/n through ten. Replace s by U, take the larger of the two rounded lower bounds, then minimize over m.

       n   2   3   4   5

       m min   6   4   3   3

       d min   14   10   5   4

       n·d   28   30   20   20

Thus nd≥20 on each split row. This table uses only the relaxed integer inequalities. The later independent histogram calculation improves some rows.

For instance at n=5 and m=3 we have U=96 and b=24, so d≥4 by the first inequality. At n=2 and m=10 the second gives 3d≥40, hence d≥14.

Lean branches on 0≤n≤5 and 0≤m≤10, retaining nm≥11 and both dispersion bounds.

## 18   From split rows to total deficit

With l split rows, each unsplit row occupies an entire column. Column sums are also eleven, so these full columns are distinct and unavailable to split rows. Each split row therefore has at most l occupied cells.

### A counting proof without choosing columns

Fix a split row i. In any column it occupies, unsplit rows contribute nothing. Hence that column obtains all eleven units from split rows. Summing over columns occupied by row i cannot exceed the total capacity of all l split rows.

    11nᵢ ≤ 11l ,     20 ≤ nᵢ dᵢ ≤ l dᵢ

Sum the second inequality over split rows. If l>0 cancel l and use the budget of section 13 to get

    20l ≤ l Σᵢ dᵢ ,     20 ≤ Σᵢ dᵢ ≤ 550−M′ .

This explains the multiplier n in the local estimate. Using only d≥4 on each row would fail to exclude just two split rows.

## 19   The asymmetric threshold and its consequences

When M′≥531 the total shortfall is at most nineteen. There are no split rows, so all old block vertices remain monochromatic for the second colouring. Thus B⊆B′. Since the reference has size 550, study 593 forces the second count to be 550 too.

Equality of unions and the double-saturation result now give uniqueness. For the reference it suffices to assume M≥536 because study 593 restores saturation first. Consequently

    M≥536 ,     M′≥531    ⇒    M=M′=550 .

### A symmetric sum condition and its boundary

If the sum is at least 1081, one count reaches 536. That count must be 550 and the other at least 531. Interchange the roles if needed. At sum 1080 the arithmetic possibility of 550 and 530 survives our proof.

For a pentagon admitting a saturated colouring, every inequivalent eligible colouring has M′≤530. Without the reference, the argument provides no general threshold of 531.

## 20   Checking marginal histograms

### The computational problem

Given one row a and a proposed q, for each colour count the hᵣ vertices with multiplicity r among the q newly mixed vertices. For one cell put b=a(11−a) and write d for the cell value e. Its histogram must satisfy

    Σhᵣ=q ,    Σr hᵣ=5(b+d) ,    Σr(r−1) hᵣ=20d .

Upon choosing h₃=j and h₄=k, the remaining three entries are fixed by elimination.

    h₂=10d−3j−6k ,     h₁=5b−15d+3j+8k

    h₀=q−5b+5d−j−3k

Nonnegativity of h₂ gives 6k≤10d and 3j≤10d−6k. For each d it suffices to store a solution minimizing the number of positive entries. Adding zero entries accommodates larger q.

Cell loss ranges from zero to a(a−1) by nonnegativity of joint block size. The cell minima are not assumed simultaneously attainable. Their sum must still be tested.

## 21   Two checks of the integer tables

Let Eⱼ(q) collect the cell losses d admitting a histogram at q. The required total is q−s. The first algorithm adds the admissible values one cell at a time, retaining a decomposition for every reachable sum and dropping nonnegative sums above q−s.

The second algorithm reverses the order, using bit l of a nonnegative integer to mark a reachable sum l. Shift left by each admissible d and combine by bitwise union. Equivalently test whether the indicated coefficient is nonzero.

    [X^(q−s)]   ∏ⱼ ( Σ(d∈Eⱼ(q)) X^d ) > 0

The methods share the cell sets and cross-check the aggregation step. Sorting five nonnegative integers summing to eleven leaves 37 profiles. The table compares minimum losses among split profiles.

       n   2   3   4   5

       d min   30   20   12   4

       n·d   60   60   48   20

The test uses independent colour marginals. The five histograms must fit the same q vertices to yield joint row types, which must in turn satisfy common-neighbour constraints in the graph.

## 22   At an exact loss of twenty

Using the integer check of section 21, suppose a saturated reference admits a competitor with M′=530. Some row must split, since otherwise M′=550. With two, three or four split rows their supports are bounded by that number. Total losses would be at least 60, 60 or 48 respectively, all impossible.

All five rows must split and each loss is four. The only profile allowing that loss in the tables is (2,2,2,2,3). Column sums force the five threes into distinct columns. Relabelling gives the intersection matrix

    a = 2J + I    (5 × 5) ,       e = 4I .

The second identity follows from q=100 and 120≤100+5e at each largest cell. Every joint block then has size two. The intersection of the unions has 50 points and the two exclusive counts are 500 and 480.

Each new column also has deficit four. Equality in section 13 localizes all repeated-colour contributions to old blocks. This boundary description uses the tables and is not an input to the Lean proof of the main theorem.

## 23   Proof index and replication

### Kernel entry points

Common601.lean defines stable sets and derives core balance from walks. Q601.global gives identical unions, identical mixed sets and a two-sided colour matching when both local data sets reach 536. The theorem fixedCore verifies uniqueness of the matching.

In Mixed601.lean, Anchor.collision and repeated allocate ordered pairs. The theorem totalBudget accounts for the losses across all blocks. The two cell bounds appear in ceilings, and mismatchFree detects unsplit rows.

In P601.lean, Split601.hardSplit, capacity and gap20 pass from a local product to the global inequality. The two main threshold theorems are asymmetric and combined.

### Verification limits

Run sh replay.sh after extraction to check the three new modules and dependencies. Run python check.py for the 600-row array and 37 marginal profiles. The main proof imports no numerical table. Marginal minima, the boundary analysis and the local array example are supplemental computations.

## 24   Reading the numerical appendix

Profiles are sorted, ignoring colour names. The unsplit case (0,0,0,0,11) has only q=d=0. The other 36 profiles occupy eighteen sheets. Each entry gives the full admissible set of q and one marginal certificate at its minimum.

Inside a table a is the cell width, b=a(11−a), e the cell loss and t the number of joint monochromatic points. The last five columns are h₀ through h₄. Check each cell by

    t+e=a(a−1) ,     Σhᵣ=q ,     Σr hᵣ=5(b+e)

    2h₂+6h₃+12h₄=20e ,     Σⱼ tᵢⱼ=110−q .

For (0,0,0,1,10) the singleton cell cannot contribute repeats. Its fifty incidences occupy fifty different rows. The larger cell must supply four entries on each, forcing q=50. Some later admissible sets have holes, so retaining just the endpoints loses information.

The file profiles.csv records all admissible sets. The file histograms.csv gives a shortest positive histogram at each feasible width and cell loss. None of these certificates constructs a Moore graph.

## A01   Marginal witnesses at the minimum

### Profile (0, 0, 0, 1, 10)

Support 2, dispersion 20. The largest cell gives d≥14. The marginal minimum is 30.

    q ∈ { 50 }      •      min q = 50

       a   b   e   t   h₀   h₁   h₂   h₃   h₄

       0   0   0   0   50   0   0   0   0

       0   0   0   0   50   0   0   0   0

       0   0   0   0   50   0   0   0   0

       1   10   0   0   0   50   0   0   0

       10   10   30   60   0   0   0   0   50

    Σt = 60 ,    ΣL = 250 ,    Σr(r−1)hᵣ = 600

### Profile (0, 0, 0, 2, 9)

Support 2, dispersion 36. The largest cell gives d≥24. The marginal minimum is 44.

    q ∈ { 80–92 }      •      min q = 80

       a   b   e   t   h₀   h₁   h₂   h₃   h₄

       0   0   0   0   80   0   0   0   0

       0   0   0   0   80   0   0   0   0

       0   0   0   0   80   0   0   0   0

       2   18   2   0   0   60   20   0   0

       9   18   42   30   0   0   0   20   60

    Σt = 30 ,    ΣL = 400 ,    Σr(r−1)hᵣ = 880

## A02   Marginal witnesses at the minimum

### Profile (0, 0, 0, 3, 8)

Support 2, dispersion 48. The largest cell gives d≥32. The marginal minimum is 42.

    q ∈ { 90–110 }      •      min q = 90

       a   b   e   t   h₀   h₁   h₂   h₃   h₄

       0   0   0   0   90   0   0   0   0

       0   0   0   0   90   0   0   0   0

       0   0   0   0   90   0   0   0   0

       3   24   6   0   0   30   60   0   0

       8   24   36   20   0   0   0   60   30

    Σt = 20 ,    ΣL = 450 ,    Σr(r−1)hᵣ = 840

### Profile (0, 0, 0, 4, 7)

Support 2, dispersion 56. The largest cell gives d≥38. The marginal minimum is 38.

    q ∈ { 94–110 }      •      min q = 94

       a   b   e   t   h₀   h₁   h₂   h₃   h₄

       0   0   0   0   94   0   0   0   0

       0   0   0   0   94   0   0   0   0

       0   0   0   0   94   0   0   0   0

       4   28   10   2   0   1   91   1   1

       7   28   28   14   0   0   4   88   2

    Σt = 16 ,    ΣL = 470 ,    Σr(r−1)hᵣ = 760

## A03   Marginal witnesses at the minimum

### Profile (0, 0, 0, 5, 6)

Support 2, dispersion 60. The largest cell gives d≥40. The marginal minimum is 40.

    q ∈ { 100–110 }      •      min q = 100

       a   b   e   t   h₀   h₁   h₂   h₃   h₄

       0   0   0   0   100   0   0   0   0

       0   0   0   0   100   0   0   0   0

       0   0   0   0   100   0   0   0   0

       5   30   10   10   0   0   100   0   0

       6   30   30   0   0   0   0   100   0

    Σt = 10 ,    ΣL = 500 ,    Σr(r−1)hᵣ = 800

### Profile (0, 0, 1, 1, 9)

Support 3, dispersion 38. The largest cell gives d≥22. The marginal minimum is 42.

    q ∈ { 80–90, 92 }      •      min q = 80

       a   b   e   t   h₀   h₁   h₂   h₃   h₄

       0   0   0   0   80   0   0   0   0

       0   0   0   0   80   0   0   0   0

       1   10   0   0   30   50   0   0   0

       1   10   0   0   30   50   0   0   0

       9   18   42   30   0   0   0   20   60

    Σt = 30 ,    ΣL = 400 ,    Σr(r−1)hᵣ = 840

## A04   Marginal witnesses at the minimum

### Profile (0, 0, 1, 2, 8)

Support 3, dispersion 52. The largest cell gives d≥28. The marginal minimum is 38.

    q ∈ { 90–110 }      •      min q = 90

       a   b   e   t   h₀   h₁   h₂   h₃   h₄

       0   0   0   0   90   0   0   0   0

       0   0   0   0   90   0   0   0   0

       1   10   0   0   40   50   0   0   0

       2   18   2   0   10   60   20   0   0

       8   24   36   20   0   0   0   60   30

    Σt = 20 ,    ΣL = 450 ,    Σr(r−1)hᵣ = 760

### Profile (0, 0, 1, 3, 7)

Support 3, dispersion 62. The largest cell gives d≥32. The marginal minimum is 32.

    q ∈ { 94–110 }      •      min q = 94

       a   b   e   t   h₀   h₁   h₂   h₃   h₄

       0   0   0   0   94   0   0   0   0

       0   0   0   0   94   0   0   0   0

       1   10   0   0   44   50   0   0   0

       3   24   6   0   4   30   60   0   0

       7   28   26   16   0   0   14   78   2

    Σt = 16 ,    ΣL = 470 ,    Σr(r−1)hᵣ = 640

## A05   Marginal witnesses at the minimum

### Profile (0, 0, 1, 4, 6)

Support 3, dispersion 68. The largest cell gives d≥32. The marginal minimum is 32.

    q ∈ { 100–110 }      •      min q = 100

       a   b   e   t   h₀   h₁   h₂   h₃   h₄

       0   0   0   0   100   0   0   0   0

       0   0   0   0   100   0   0   0   0

       1   10   0   0   50   50   0   0   0

       4   28   8   4   0   20   80   0   0

       6   30   24   6   0   0   30   70   0

    Σt = 10 ,    ΣL = 500 ,    Σr(r−1)hᵣ = 640

### Profile (0, 0, 1, 5, 5)

Support 3, dispersion 70. The largest cell gives d≥30. The marginal minimum is 30.

    q ∈ { 100–110 }      •      min q = 100

       a   b   e   t   h₀   h₁   h₂   h₃   h₄

       0   0   0   0   100   0   0   0   0

       0   0   0   0   100   0   0   0   0

       1   10   0   0   50   50   0   0   0

       5   30   10   10   0   0   100   0   0

       5   30   20   0   0   0   50   50   0

    Σt = 10 ,    ΣL = 500 ,    Σr(r−1)hᵣ = 600

## A06   Marginal witnesses at the minimum

### Profile (0, 0, 2, 2, 7)

Support 3, dispersion 64. The largest cell gives d≥30. The marginal minimum is 30.

    q ∈ { 94–110 }      •      min q = 94

       a   b   e   t   h₀   h₁   h₂   h₃   h₄

       0   0   0   0   94   0   0   0   0

       0   0   0   0   94   0   0   0   0

       2   18   0   2   4   90   0   0   0

       2   18   2   0   14   60   20   0   0

       7   28   28   14   0   0   4   88   2

    Σt = 16 ,    ΣL = 470 ,    Σr(r−1)hᵣ = 600

### Profile (0, 0, 2, 3, 6)

Support 3, dispersion 72. The largest cell gives d≥28. The marginal minimum is 28.

    q ∈ { 100–110 }      •      min q = 100

       a   b   e   t   h₀   h₁   h₂   h₃   h₄

       0   0   0   0   100   0   0   0   0

       0   0   0   0   100   0   0   0   0

       2   18   0   2   10   90   0   0   0

       3   24   4   2   0   60   40   0   0

       6   30   24   6   0   0   30   70   0

    Σt = 10 ,    ΣL = 500 ,    Σr(r−1)hᵣ = 560

## A07   Marginal witnesses at the minimum

### Profile (0, 0, 2, 4, 5)

Support 3, dispersion 76. The largest cell gives d≥24. The marginal minimum is 24.

    q ∈ { 100–110 }      •      min q = 100

       a   b   e   t   h₀   h₁   h₂   h₃   h₄

       0   0   0   0   100   0   0   0   0

       0   0   0   0   100   0   0   0   0

       2   18   0   2   10   90   0   0   0

       4   28   8   4   0   20   80   0   0

       5   30   16   4   0   0   70   30   0

    Σt = 10 ,    ΣL = 500 ,    Σr(r−1)hᵣ = 480

### Profile (0, 0, 3, 3, 5)

Support 3, dispersion 78. The largest cell gives d≥22. The marginal minimum is 22.

    q ∈ { 100–110 }      •      min q = 100

       a   b   e   t   h₀   h₁   h₂   h₃   h₄

       0   0   0   0   100   0   0   0   0

       0   0   0   0   100   0   0   0   0

       3   24   4   2   0   60   40   0   0

       3   24   4   2   0   60   40   0   0

       5   30   14   6   0   0   80   20   0

    Σt = 10 ,    ΣL = 500 ,    Σr(r−1)hᵣ = 440

## A08   Marginal witnesses at the minimum

### Profile (0, 0, 3, 4, 4)

Support 3, dispersion 80. The largest cell gives d≥14. The marginal minimum is 20.

    q ∈ { 100–110 }      •      min q = 100

       a   b   e   t   h₀   h₁   h₂   h₃   h₄

       0   0   0   0   100   0   0   0   0

       0   0   0   0   100   0   0   0   0

       3   24   4   2   0   60   40   0   0

       4   28   8   4   0   20   80   0   0

       4   28   8   4   0   20   80   0   0

    Σt = 10 ,    ΣL = 500 ,    Σr(r−1)hᵣ = 400

### Profile (0, 1, 1, 1, 8)

Support 4, dispersion 54. The largest cell gives d≥26. The marginal minimum is 36.

    q ∈ { 90–110 }      •      min q = 90

       a   b   e   t   h₀   h₁   h₂   h₃   h₄

       0   0   0   0   90   0   0   0   0

       1   10   0   0   40   50   0   0   0

       1   10   0   0   40   50   0   0   0

       1   10   0   0   40   50   0   0   0

       8   24   36   20   0   0   0   60   30

    Σt = 20 ,    ΣL = 450 ,    Σr(r−1)hᵣ = 720

## A09   Marginal witnesses at the minimum

### Profile (0, 1, 1, 2, 7)

Support 4, dispersion 66. The largest cell gives d≥28. The marginal minimum is 28.

    q ∈ { 94–110 }      •      min q = 94

       a   b   e   t   h₀   h₁   h₂   h₃   h₄

       0   0   0   0   94   0   0   0   0

       1   10   0   0   44   50   0   0   0

       1   10   0   0   44   50   0   0   0

       2   18   0   2   4   90   0   0   0

       7   28   28   14   0   0   4   88   2

    Σt = 16 ,    ΣL = 470 ,    Σr(r−1)hᵣ = 560

### Profile (0, 1, 1, 3, 6)

Support 4, dispersion 74. The largest cell gives d≥26. The marginal minimum is 26.

    q ∈ { 100–110 }      •      min q = 100

       a   b   e   t   h₀   h₁   h₂   h₃   h₄

       0   0   0   0   100   0   0   0   0

       1   10   0   0   50   50   0   0   0

       1   10   0   0   50   50   0   0   0

       3   24   4   2   0   60   40   0   0

       6   30   22   8   0   0   40   60   0

    Σt = 10 ,    ΣL = 500 ,    Σr(r−1)hᵣ = 520

## A10   Marginal witnesses at the minimum

### Profile (0, 1, 1, 4, 5)

Support 4, dispersion 78. The largest cell gives d≥22. The marginal minimum is 22.

    q ∈ { 100–110 }      •      min q = 100

       a   b   e   t   h₀   h₁   h₂   h₃   h₄

       0   0   0   0   100   0   0   0   0

       1   10   0   0   50   50   0   0   0

       1   10   0   0   50   50   0   0   0

       4   28   8   4   0   20   80   0   0

       5   30   14   6   0   0   80   20   0

    Σt = 10 ,    ΣL = 500 ,    Σr(r−1)hᵣ = 440

### Profile (0, 1, 2, 2, 6)

Support 4, dispersion 76. The largest cell gives d≥24. The marginal minimum is 24.

    q ∈ { 100–110 }      •      min q = 100

       a   b   e   t   h₀   h₁   h₂   h₃   h₄

       0   0   0   0   100   0   0   0   0

       1   10   0   0   50   50   0   0   0

       2   18   0   2   10   90   0   0   0

       2   18   0   2   10   90   0   0   0

       6   30   24   6   0   0   30   70   0

    Σt = 10 ,    ΣL = 500 ,    Σr(r−1)hᵣ = 480

## A11   Marginal witnesses at the minimum

### Profile (0, 1, 2, 3, 5)

Support 4, dispersion 82. The largest cell gives d≥18. The marginal minimum is 18.

    q ∈ { 100–110 }      •      min q = 100

       a   b   e   t   h₀   h₁   h₂   h₃   h₄

       0   0   0   0   100   0   0   0   0

       1   10   0   0   50   50   0   0   0

       2   18   0   2   10   90   0   0   0

       3   24   4   2   0   60   40   0   0

       5   30   14   6   0   0   80   20   0

    Σt = 10 ,    ΣL = 500 ,    Σr(r−1)hᵣ = 360

### Profile (0, 1, 2, 4, 4)

Support 4, dispersion 84. The largest cell gives d≥10. The marginal minimum is 16.

    q ∈ { 100–110 }      •      min q = 100

       a   b   e   t   h₀   h₁   h₂   h₃   h₄

       0   0   0   0   100   0   0   0   0

       1   10   0   0   50   50   0   0   0

       2   18   0   2   10   90   0   0   0

       4   28   8   4   0   20   80   0   0

       4   28   8   4   0   20   80   0   0

    Σt = 10 ,    ΣL = 500 ,    Σr(r−1)hᵣ = 320

## A12   Marginal witnesses at the minimum

### Profile (0, 1, 3, 3, 4)

Support 4, dispersion 86. The largest cell gives d≥9. The marginal minimum is 16.

    q ∈ { 102–110 }      •      min q = 102

       a   b   e   t   h₀   h₁   h₂   h₃   h₄

       0   0   0   0   102   0   0   0   0

       1   10   0   0   52   50   0   0   0

       3   24   4   2   2   60   40   0   0

       3   24   4   2   2   60   40   0   0

       4   28   8   4   2   20   80   0   0

    Σt = 8 ,    ΣL = 510 ,    Σr(r−1)hᵣ = 320

### Profile (0, 2, 2, 2, 5)

Support 4, dispersion 84. The largest cell gives d≥16. The marginal minimum is 16.

    q ∈ { 100–110 }      •      min q = 100

       a   b   e   t   h₀   h₁   h₂   h₃   h₄

       0   0   0   0   100   0   0   0   0

       2   18   0   2   10   90   0   0   0

       2   18   0   2   10   90   0   0   0

       2   18   0   2   10   90   0   0   0

       5   30   16   4   0   0   70   30   0

    Σt = 10 ,    ΣL = 500 ,    Σr(r−1)hᵣ = 320

## A13   Marginal witnesses at the minimum

### Profile (0, 2, 2, 3, 4)

Support 4, dispersion 88. The largest cell gives d≥9. The marginal minimum is 12.

    q ∈ { 100–110 }      •      min q = 100

       a   b   e   t   h₀   h₁   h₂   h₃   h₄

       0   0   0   0   100   0   0   0   0

       2   18   0   2   10   90   0   0   0

       2   18   0   2   10   90   0   0   0

       3   24   4   2   0   60   40   0   0

       4   28   8   4   0   20   80   0   0

    Σt = 10 ,    ΣL = 500 ,    Σr(r−1)hᵣ = 240

### Profile (0, 2, 3, 3, 3)

Support 4, dispersion 90. The largest cell gives d≥5. The marginal minimum is 12.

    q ∈ { 102–110 }      •      min q = 102

       a   b   e   t   h₀   h₁   h₂   h₃   h₄

       0   0   0   0   102   0   0   0   0

       2   18   0   2   12   90   0   0   0

       3   24   4   2   2   60   40   0   0

       3   24   4   2   2   60   40   0   0

       3   24   4   2   2   60   40   0   0

    Σt = 8 ,    ΣL = 510 ,    Σr(r−1)hᵣ = 240

## A14   Marginal witnesses at the minimum

### Profile (1, 1, 1, 1, 7)

Support 5, dispersion 68. The largest cell gives d≥26. The marginal minimum is 26.

    q ∈ { 94–110 }      •      min q = 94

       a   b   e   t   h₀   h₁   h₂   h₃   h₄

       1   10   0   0   44   50   0   0   0

       1   10   0   0   44   50   0   0   0

       1   10   0   0   44   50   0   0   0

       1   10   0   0   44   50   0   0   0

       7   28   26   16   0   0   14   78   2

    Σt = 16 ,    ΣL = 470 ,    Σr(r−1)hᵣ = 520

### Profile (1, 1, 1, 2, 6)

Support 5, dispersion 78. The largest cell gives d≥22. The marginal minimum is 22.

    q ∈ { 100–110 }      •      min q = 100

       a   b   e   t   h₀   h₁   h₂   h₃   h₄

       1   10   0   0   50   50   0   0   0

       1   10   0   0   50   50   0   0   0

       1   10   0   0   50   50   0   0   0

       2   18   0   2   10   90   0   0   0

       6   30   22   8   0   0   40   60   0

    Σt = 10 ,    ΣL = 500 ,    Σr(r−1)hᵣ = 440

## A15   Marginal witnesses at the minimum

### Profile (1, 1, 1, 3, 5)

Support 5, dispersion 84. The largest cell gives d≥16. The marginal minimum is 16.

    q ∈ { 100–110 }      •      min q = 100

       a   b   e   t   h₀   h₁   h₂   h₃   h₄

       1   10   0   0   50   50   0   0   0

       1   10   0   0   50   50   0   0   0

       1   10   0   0   50   50   0   0   0

       3   24   4   2   0   60   40   0   0

       5   30   12   8   0   0   90   10   0

    Σt = 10 ,    ΣL = 500 ,    Σr(r−1)hᵣ = 320

### Profile (1, 1, 1, 4, 4)

Support 5, dispersion 86. The largest cell gives d≥9. The marginal minimum is 16.

    q ∈ { 102–110 }      •      min q = 102

       a   b   e   t   h₀   h₁   h₂   h₃   h₄

       1   10   0   0   52   50   0   0   0

       1   10   0   0   52   50   0   0   0

       1   10   0   0   52   50   0   0   0

       4   28   8   4   2   20   80   0   0

       4   28   8   4   2   20   80   0   0

    Σt = 8 ,    ΣL = 510 ,    Σr(r−1)hᵣ = 320

## A16   Marginal witnesses at the minimum

### Profile (1, 1, 2, 2, 5)

Support 5, dispersion 86. The largest cell gives d≥14. The marginal minimum is 14.

    q ∈ { 100–110 }      •      min q = 100

       a   b   e   t   h₀   h₁   h₂   h₃   h₄

       1   10   0   0   50   50   0   0   0

       1   10   0   0   50   50   0   0   0

       2   18   0   2   10   90   0   0   0

       2   18   0   2   10   90   0   0   0

       5   30   14   6   0   0   80   20   0

    Σt = 10 ,    ΣL = 500 ,    Σr(r−1)hᵣ = 280

### Profile (1, 1, 2, 3, 4)

Support 5, dispersion 90. The largest cell gives d≥9. The marginal minimum is 12.

    q ∈ { 102–110 }      •      min q = 102

       a   b   e   t   h₀   h₁   h₂   h₃   h₄

       1   10   0   0   52   50   0   0   0

       1   10   0   0   52   50   0   0   0

       2   18   0   2   12   90   0   0   0

       3   24   4   2   2   60   40   0   0

       4   28   8   4   2   20   80   0   0

    Σt = 8 ,    ΣL = 510 ,    Σr(r−1)hᵣ = 240

## A17   Marginal witnesses at the minimum

### Profile (1, 1, 3, 3, 3)

Support 5, dispersion 92. The largest cell gives d≥5. The marginal minimum is 12.

    q ∈ { 104–110 }      •      min q = 104

       a   b   e   t   h₀   h₁   h₂   h₃   h₄

       1   10   0   0   54   50   0   0   0

       1   10   0   0   54   50   0   0   0

       3   24   4   2   4   60   40   0   0

       3   24   4   2   4   60   40   0   0

       3   24   4   2   4   60   40   0   0

    Σt = 6 ,    ΣL = 520 ,    Σr(r−1)hᵣ = 240

### Profile (1, 2, 2, 2, 4)

Support 5, dispersion 92. The largest cell gives d≥8. The marginal minimum is 8.

    q ∈ { 100–110 }      •      min q = 100

       a   b   e   t   h₀   h₁   h₂   h₃   h₄

       1   10   0   0   50   50   0   0   0

       2   18   0   2   10   90   0   0   0

       2   18   0   2   10   90   0   0   0

       2   18   0   2   10   90   0   0   0

       4   28   8   4   0   20   80   0   0

    Σt = 10 ,    ΣL = 500 ,    Σr(r−1)hᵣ = 160

## A18   Marginal witnesses at the minimum

### Profile (1, 2, 2, 3, 3)

Support 5, dispersion 94. The largest cell gives d≥5. The marginal minimum is 8.

    q ∈ { 102–110 }      •      min q = 102

       a   b   e   t   h₀   h₁   h₂   h₃   h₄

       1   10   0   0   52   50   0   0   0

       2   18   0   2   12   90   0   0   0

       2   18   0   2   12   90   0   0   0

       3   24   4   2   2   60   40   0   0

       3   24   4   2   2   60   40   0   0

    Σt = 8 ,    ΣL = 510 ,    Σr(r−1)hᵣ = 160

### Profile (2, 2, 2, 2, 3)

Support 5, dispersion 96. The largest cell gives d≥4. The marginal minimum is 4.

    q ∈ { 100–110 }      •      min q = 100

       a   b   e   t   h₀   h₁   h₂   h₃   h₄

       2   18   0   2   10   90   0   0   0

       2   18   0   2   10   90   0   0   0

       2   18   0   2   10   90   0   0   0

       2   18   0   2   10   90   0   0   0

       3   24   4   2   0   60   40   0   0

    Σt = 10 ,    ΣL = 500 ,    Σr(r−1)hᵣ = 80
