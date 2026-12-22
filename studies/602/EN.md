# 602　Pair correlations and a gap of one hundred

Zijia Zhang　·　2026-12-23　·　Working paper, not peer reviewed. Directed by the author with research, proof and writing assistance from ChatGPT.

### A second colouring at a fixed pentagon

Fix a pentagon in a hypothetical Moore graph of degree 57 and diameter two. At each pentagon vertex, partition its 55 neighbours outside the pentagon evenly into five colours. Require every edge within the rim to preserve colour. Count a far vertex if all five of its rim neighbours have the same colour.

> **If the first count is at least 536 and the second at least 451, both counts equal 550 and a unique relabelling matches the two colourings. At a second count of 450 the two monochromatic sets intersect in exactly 50 or 450 vertices.**

The first colouring provides 2420 rainbow rows with five pairwise independent coordinates. They bound the number of monochromatic vertices gained by recolouring. Three integral certificates show that both endpoint branches survive the second moments.

## 01   Where the earlier gap loses information

The earlier study debited colour collisions separately inside each old monochromatic block. The difficulty is that a lost vertex can be replaced by a new monochromatic vertex from outside all old blocks. With unrestricted replacement, even a loss of a hundred rows in each of five blocks need leave only a modest net deficit.

Write B and B′ for the old and new monochromatic sets. When the old count is 550, the accounting identity is

    D = 550 − |B′| = |B ∖ B′| − |B′ ∖ B| .

The source of a gain is completely specified. For a rainbow row to become monochromatic in new colour j, its chosen vertex of every old colour must now lie in j. Each pair of old colours gives a separate ceiling. Taking the smallest of the ten ceilings sharply limits compensation.

We derive those ceilings and then add column costs to row charges. Both terms occur in a single identity, which prevents double counting.

## 02   The three zones of a pentagon

Let A be the adjacency operator of the finite simple graph. Adjacent vertices have no common neighbour and distinct nonadjacent vertices have exactly one. The constant vector has eigenvalue 57. With J the all-ones matrix we have

    A² + A = 56 I + J .

Outside the pentagon C, a vertex with a neighbour on C belongs to the rim R. All remaining vertices form F. Sets also denote indicator functions. A vertex outside C with two neighbours on it would create a triangle or a quadrangle. Hence R has 275 vertices and F has 2970.

    AC = 2C + R ,       AR = 55C + 2R + 5F .

Apply A again to obtain the second identity. In particular a rim vertex has two rim neighbours and 54 far neighbours. Every far neighbourhood on the rim can therefore be read as a row with exactly five positions.

## 03   Choosing the reference colouring

An admissible colouring uses each of five colours eleven times in the external neighbourhood of each pentagon vertex. Adjacent rim vertices have equal colours. Far labels are determined by the colouring. Five equal neighbours give a monochromatic label in that colour. All other rows are mixed. Write M for the total monochromatic count.

A substantial input from the earlier series is the restoration theorem of study 593. Under these hypotheses, M at least 536 forces M equal to 550, with 110 vertices per monochromatic block and every remaining row rainbow. The proof of this input is recompiled with its dependencies during replay.

Use Wᵢ for a reference rim class, Pᵢ for its monochromatic block and Q for the rainbow region. The sum of the five Pᵢ is B. Primes indicate the second colouring. Here Q′ need only be mixed.

    |Q| = 2970 − 550 = 2420 .

## 04   Intersections on the rim

Form the intersection Uᵢⱼ of old rim class i with new class j. Both colourings are constant along rim edges. Each intersection is a union of connected components of the graph induced by R. In this paper a stable set means such an edge-closed set. It need not be independent.

    Uᵢⱼ = Wᵢ ∩ W′ⱼ ,       AUᵢⱼ = 2Uᵢⱼ   on R .

For any stable U let h be AU on C. At a core vertex the two-step identity says that three times h plus the h-values of the two neighbouring core vertices equals the constant |U|. Put w equal to 5h minus |U|. At a positive maximum of the absolute value of w the resulting homogeneous equation would force three times that maximum to be at most twice itself.

Thus each core vertex has |U|/5 neighbours in U. Define aᵢⱼ to be that integer for the intersection. All row and column sums of the resulting matrix equal 11.

## 05   A local formula for far incidences

For a stable set U write m for its width, the number of its neighbours at each core vertex. Let pᵁ be AU on F and zero elsewhere. The three terms in the following expression have disjoint supports.

    AU = m C + 2U + pᵁ .

Apply A once more and substitute the identity for A²U plus AU. The right hand side of that identity is 56U plus the constant 5m. Expand all three resulting copies of AU and keep the core and rim terms explicit. This gives

    A pᵁ = 50U + 5m − m(5C + R) − 3pᵁ .

> **At a rim vertex x, sum the U-counts seen by all its far neighbours. The result is exactly 50U(x) plus 4m.**

The constant 4m supplies the contribution common to different cells. The coefficient 50 distinguishes overlapping from disjoint sets. Dropping the rim term would destroy the pairwise independence obtained below.

## 06   The bilinear identity

Take a second stable set V of width n. Since pᵁ vanishes outside the far region, in its inner product with the far count of V one can replace the second argument by AV. Symmetry of the adjacency matrix then moves the operator back to the first argument.

    ⟨pᵁ, pⱽ⟩ = ⟨A pᵁ, V⟩ = 50 |U ∩ V| + 20mn .

The last term comes from 5n vertices contributing 4m each. There is no need to prove a new closure property for the union. The two sets need not arise from the same partition.

For different cells the intersection term vanishes. Using the same cell twice gives 250m plus 20m². On the other hand, summing the three regions of AU yields a total of 270m on F. Subtracting that first moment recovers the factorial moment of study 601.

    Σ pᵁ(pᵁ−1) = 20m(m−1) .

## 07   Coordinates on old rainbow rows

In each row of the old rainbow region Q each old colour occurs once. Order the five positions by their old colours. Write Xᵢ for the new colour at position i. The far count of cell Uᵢⱼ on Q is the indicator of the event Xᵢ equals j.

A rim point of old colour i has ten neighbours in Pᵢ. To check this, take U equal to Wᵢ in the local formula of section 5. Of the 54 far neighbours, each one in Pᵢ contributes five and each of the others one.

    54 + 4t = 50 + 44 ,       t = 10 .

Every cell therefore contributes 50aᵢⱼ occurrences on Pᵢ and none on any other old block. Subtract this from the total 270aᵢⱼ to obtain its count on Q.

    |{x ∈ Q : Xᵢ(x) = j}| = 220aᵢⱼ .

## 08   Pairwise independence

Take distinct old colours i and l. A row in an old monochromatic block cannot contain both. All products of the counts for cells Uᵢⱼ and Uₗₖ therefore come from Q. The cells are disjoint whether or not the new colours j and k coincide. Section 6 gives

    |{x ∈ Q : Xᵢ(x) = j, Xₗ(x) = k}| = 20aᵢⱼ aₗₖ .

> **Under the uniform distribution on Q the five coordinates are pairwise independent. The law at coordinate i is row i of the intersection matrix divided by 11.**

The normalization uses 2420 equal to 20 times 121. Joint independence of all five coordinates does not follow. In the dense endpoint model below, for example, the probability that all five coordinates equal a prescribed colour is 80/2420. Multiplying the five marginal probabilities would give only 48/11⁵.

## 09   Ten ceilings on a gain

Let gⱼ count the old rainbow rows that become constant in colour j. Choose different old colours i and l. Every such gain belongs to the event that Xᵢ and Xₗ are both j. Applying section 8 for each pair gives the required bound.

    0 ≤ gⱼ ≤ 20 min { aᵢⱼ aₗⱼ : i < l } .

Sort column j into increasing order v. Its minimum product is the product of the two smallest entries. A zero forbids all gains. If the first entry is one, the second is at most two since the other four sum to ten. If the first entry is two, the other four sum to nine and the second entry must again be two.

    v₁ = 0, 1, 2     ⇒     gⱼ ≤ 0, 40, 80 .

Conversely a gain above 40 forces four twos and one three in that column. A gain above 80 is incompatible with the model.

## 10   Disjoint terms in the deficit

Write tᵢⱼ for the size of the intersection of Pᵢ and P′ⱼ, and a for the cell width. On Pᵢ let r count the occurrences of new colour j. Its factorial moment is 20a(a−1). Exactly tᵢⱼ rows constant in j use twenty units each.

    bᵢⱼ = a(11−a) ,      eᵢⱼ = a(a−1) − tᵢⱼ ≥ 0 .

Denote the row sums of b and e by sᵢ and dᵢ respectively. Let Lⱼ be the column sum of b. The number of old block rows no longer monochromatic is qᵢ. The matrix row sum of eleven gives

    qᵢ = 110 − Σⱼ tᵢⱼ = sᵢ + dᵢ .

New monochromatic points come from the column sum of t and from gⱼ on Q. Define cⱼ as Lⱼ minus gⱼ. Interchanging the two finite sums yields two forms of the same account.

    D = Σᵢ qᵢ − Σⱼ gⱼ = Σᵢ dᵢ + Σⱼ cⱼ .

## 11   The least cost of a split column

Call a column intact if it contains 11, and split otherwise. For a split column v write L for the sum of vᵢ(11−vᵢ) and g for its gain. The following three cases exhaust the integer possibilities.

A zero entry forces g to vanish. At least two entries are positive. Each lies between 1 and 10 and contributes at least 10 to L. When the smallest entry is one, all entries lie between 1 and 7. The identity below yields L at least 68 on summation.

    x(11−x) − (3x+7) = (x−1)(7−x) ≥ 0 .

Now g is at most 40, so the cost is at least 28. Finally a minimum entry of two gives L equal to 96 and g at most 80. Combining the cases gives

> **Every split column has cost at least 16. A cost below 20 forces a permutation of 2, 2, 2, 2, 3 with gain at least 77.**

## 12   Two estimates inside a row

Fix an old block Pᵢ and a new colour j. Record its multiplicity r on the qᵢ rows that are now mixed. Removing the constant rows leaves the following first and factorial second moments.

    Σ r = 5(bᵢⱼ + eᵢⱼ) ,       Σ r(r−1) = 20eᵢⱼ .

For integer r both products (r−1)(r−2) and (r−2)(r−3) are nonnegative. Expand and sum separately, keeping their different dependence on q and e. This yields

    5bᵢⱼ ≤ qᵢ + 5eᵢⱼ ,       10bᵢⱼ ≤ 3qᵢ .

A width-one cell has vanishing factorial moment, so its e is zero. The first inequality gives q at least 50. For width between two and nine the second inequality gives q at least 60.

If neither type occurred, a split row could contain only zeros and tens. Its sum could not equal 11. Every split row therefore loses at least fifty old monochromatic vertices.

## 13   A residual charge for every split row

The preceding argument bounds the row loss q. To add column costs we also need the part d that has not already been counted there. Study 601 proves the sharper bound nd at least 20, where n is the number of positive cells. Here is a direct argument for the weaker bound four.

Let m be the largest width. It lies between three and ten on a split row. Use the upper bound 6x plus 6 for x(11−x), and the identity expressing the latter as 10x minus x(x−1). They imply

    s ≤ U = min(96, 110−m(m−1)) .

Insert this into the two moment inequalities with b equal to m(11−m). Since e is at most d, at least one forces d to be at least four. The table takes the rounded maximum with zero.

    6d ≥ 5b − U ,       3d ≥ 10b − 3U .

       m   3   4   5   6   7   8   9   10

       U   96   96   90   80   68   54   38   20

       d   4   8   10   20   26   26   22   14

## 14   When an old row stays intact

Suppose some old colour class remains intact. Its row has an entry 11, leaving zeros at the other four places in that column. Every other column has a zero in this row. Thus every column contains a zero and the pair ceilings force all gains to vanish together.

Let h be the number of split rows. The intact rows occupy whole, distinct columns. Deleting them and their columns leaves a square matrix of order h, still with all line sums equal to 11. If h were one, the sole remaining entry would have to be 11, contradicting the required split. A genuine change involves at least two rows.

    D = Σ qᵢ ≥ 50h ≥ 100      (0 < h < 5) .

This yields more when three or four rows split, with respective deficits at least 150 and 200. If a split row contains no cell of width one, that row alone costs at least 60, and another costs at least 50.

## 15   When all five rows split

Suppose all five rows split. An intact column would contain a cell of width 11, which would make its row intact as well. Hence every column splits and section 11 applies five times. Each row also carries the residual charge established in section 13.

    D = Σ cⱼ + Σ dᵢ ≥ 5·16 + 5·4 = 100 .

The same proof gives stability. For D at most 103, every column has cost below 20 because the other four columns require at least 64 and the five rows require 20. Each column therefore consists of four twos and a three. The gain in every column lies between 77 and 80.

Each row must then contain exactly one three as well, since five twos miss the line sum by one. Renumbering the second set of colours once determines the entire matrix.

    (aᵢⱼ) = 2J₅ + I₅ .

## 16   The two thresholds

> **Fix the same pentagon. If two admissible colourings have at least 536 and 451 monochromatic far vertices respectively, a unique permutation matches the rim classes and their monochromatic blocks. Both counts are 550.**

Apply restoration to the side reaching 536. The other side has deficit at most 99. Sections 14 and 15 exclude every matrix with a split row. Each old class therefore lies inside a new one. The classes have the same cardinality, so each inclusion is equality.

The old classes are disjoint and nonempty. Their targets must be distinct and a second matching permutation is impossible. Since rim neighbourhoods determine monochromatic membership, the same relabelling matches every far label.

The first threshold supplies a restored reference. This theorem alone gives no such conclusion for one colouring reaching 451 or even for two reaching only 451 each.

## 17   The sparse endpoint

Now let the second count be exactly 450 and suppose at least one row stays intact. There are no gains and the row losses sum to 100. Every split row costs at least 50. There must therefore be exactly two split rows, each losing precisely 50.

After deleting the three intact rows and columns we have a matrix of order two. A width between two and nine would force its row to lose at least 60. The two remaining rows are permutations of one and ten. Up to labelling we obtain

       i   0   1   2   3   4

       0   10   1   0   0   0

       1   1   10   0   0   0

       2   0   0   11   0   0

       3   0   0   0   11   0

       4   0   0   0   0   11

Each small cell contains five rim vertices. Its factorial moment is zero, so no row sees two of them. It has 50 occurrences in its old block. Exactly these 50 rows become four plus one.

## 18   The geometry of a sparse exchange

A stable cell induces a simple two-regular graph. At width one it has five vertices and is a pentagon. Exactly one of them lies in the external neighbourhood of each core vertex. It is therefore transverse to all five external neighbourhoods.

Conversely suppose a reference colouring attaining 550 has such components in two different old colours. Exchange their colours. For each core vertex the loss and gain in each affected class cancel. Every rim edge still preserves colour because neither component has any edge to the rest of the rim.

By the preceding argument two old blocks each lose 50, all other blocks stay unchanged and no rainbow row becomes monochromatic. The second colouring has exactly 450 monochromatic far vertices, all in the old monochromatic set.

This sufficiency statement has a geometric premise. The numerical certificate below establishes consistency of the counts alone and supplies no graph with these components.

## 19   The dense endpoint

Retain the second count of 450 but now split all five rows. Every inequality in section 15 must be tight. Each residual row charge equals four and each column cost equals sixteen. Every column is fixed up to order and gains eighty monochromatic points.

Relabel so that the threes are on the diagonal. Each row has dispersion 96 and loses 100 points. At its diagonal cell b equals 24. The first row moment inequality forces e at least four. The row has only four to spend, leaving zero in every other cell.

    eᵢⱼ = 4 [i=j] ,       tᵢⱼ = aᵢⱼ(aᵢⱼ−1) − eᵢⱼ = 2 .

Each new block receives ten vertices from old blocks and eighty from rainbow rows. All five new blocks have size ninety. The old and new unions meet in fifty points and their symmetric difference has size nine hundred.

## 20   A dichotomy for overlap

The two endpoint branches can be compared directly. Write h for the number of split rows. Here q counts all old monochromatic rows lost and g counts all replacements. T is the intersection size of the two monochromatic sets. The last column gives their symmetric difference.

       h   Σq   Σg   T   550−Σq+Σg   Δ

       2   100   0   450   450   100

       5   500   400   50   450   900

> **For an actual graph with an endpoint colouring, T equals either 50 or 450. Every intermediate intersection is incompatible with the adjacency identities.**

This distinction does not require a matching of the colours in advance. Given two unlabelled monochromatic sets and verified hypotheses, one intersection count identifies the branch. A table of monochromatic totals alone cannot do that.

Looking only at collisions within old blocks misses the four hundred replacements in the second row. Allowing arbitrary replacement instead would leave spurious room for a higher total.

## 21   Rows within a dense old block

Fix an old block Pᵢ. Remove the ten rows that remain monochromatic. On the remaining hundred rows each off-diagonal new colour has factorial moment zero, and so occurs zero or one times. The multiplicity r of the diagonal colour satisfies the two totals

    Σ r = 5(24 + 4) = 140 ,        Σ r(r−1) = 80 .

Sum the nonnegative integers (r−1)(r−2) over these hundred rows. The result is 80 minus 280 plus 200, exactly zero. Thus the diagonal colour occurs once or twice in each row. Its total of 140 forces forty doubled rows and sixty rainbow rows.

Each of the four off-diagonal colours occurs ninety times among the hundred rows. A doubled diagonal row misses exactly one other colour, and each such colour is missing ten times. Ignoring order within a row, the entire joint histogram of an old block is determined.

## 22   Solving the one-column moment problem

Track one new colour. Given a nonnegative integer column v summing to 11, mark each of 2420 old rainbow rows with the subset of positions that chose this colour. Require 220vᵢ occurrences at each position and 20vᵢvₗ joint occurrences at each pair.

> **The count g of rows containing all five positions can be every integer from zero to the smallest pair count, inclusive.**

Take g copies of the full set. For each pair take 20vᵢvₗ minus g copies of exactly that pair. At position i take 20vᵢ² plus 3g singleton rows. All remaining rows are empty.

    n∅ = 10L − 6g ,       L = Σ vᵢ(11−vᵢ) .

The ten pair counts sum to 10L and each is at least g, so the empty count is nonnegative. The four pairs incident with one position subtract four copies of g, restored by its singleton and the full sets. Both prescribed moments hold.

## 23   Coupling the columns

Section 22 gives the exact feasible interval for a single colour event. It does not require each position to choose exactly one new colour. Placing five separate solutions side by side can assign a position twice on one row or leave it unassigned.

To represent all colours simultaneously, give each five-tuple x a nonnegative integer multiplicity N(x). Impose the following equations for each pair of different old positions and every pair of new colours. Sums range over all 3125 tuples.

    Σ N(x) [xᵢ=j] [xₗ=k] = 20aᵢⱼ aₗₖ .

Summing over k recovers the first moments. Summing next over j recovers the number of rows. Each constant tuple has multiplicity gⱼ. These equations preserve all bilinear counts between cells of different old colours.

For cells of the same old colour the old-block histograms must also be supplied. The program checks the combined new-colour moments independently to catch transposed indices.

## 24   An integral sparse certificate

Use the numbering of section 17. Coordinates two, three and four have fixed values. The first two coordinates can take only zero and one. Thus just four tuples can occur in the old rainbow region. Their weights are forced because the first two coordinates determine the entire row.

       x   a₀ⱼ   a₁ₖ   N(x)   distinct

       00234   10   1   200   4

       01234   10   10   2000   5

       10234   1   1   20   5

       11234   1   10   200   4

The entries sum to 2420 and no row is constant. For a pair of positions involving one fixed coordinate and one variable coordinate, only the marginal counts 2200 and 220 of the variable one need checking. Two fixed coordinates occur together on every row.

Add sixty retained rows and fifty four-plus-one rows in each split block, together with the three unchanged blocks. The final monochromatic sizes are 60, 60, 110, 110, 110. There are 2520 new mixed rows.

## 25   Forbidden tuples at the dense endpoint

Put the threes on the diagonal. If distinct positions i and l both differ from j, the pair count for seeing j at both is exactly eighty. All eighty copies of the constant j row exhaust this allowance. On any nonconstant row, two positions different from j cannot both take value j.

    xᵢ = xₗ    ⇒    xᵢ ∈ {i,l}       (i ≠ l, x nonconstant) .

A colour occurs at most twice in a nonconstant row. A doubled colour must occur at its own position. Only three multiplicity partitions remain, namely five singles, one double with three singles, or two doubles with one single. Write R, S and T for their counts.

For positions i and l the initial count for both equal to i is 120. Removing the 80 constant rows leaves 40. Another 40 remain for both equal to l. The ten position pairs contribute 800 equal pairs.

    R + S + T = 2020 ,       S + 2T = 800 .

## 26   Simultaneous relabelling

Regard a tuple as a function x sending position i to colour xᵢ. Renaming old and new colours by the same permutation π preserves the cell matrix. Its action on tuples is given by

    (π · x) at π(i) = π(xᵢ) .

Apply all permutations to a row and remove duplicates to obtain an orbit. Filtering the 3125 rows leaves 780 nonconstant rows satisfying the forbidden-pattern test. Repeatedly remove the entire orbit of the lexicographically least remaining row. This gives exactly sixteen orbits.

For our certificates give every distinct tuple in an orbit the same multiplicity. This symmetry is imposed to find witnesses. A graph histogram need not obey it. Group averaging alone would also be insufficient because it could destroy integrality.

The appendix tabulates a complete two-position slice for each orbit. Symmetry recovers the other ordered pairs from that slice.

## 27   Two different dense certificates

Number the orbits from zero. The columns α and β give the weight per distinct tuple. Multiply by the orbit size for its total contribution. Unlisted orbits have weight zero in both certificates. Add eighty copies of each of the five constant tuples to each certificate.

       id   rep   size   α   β

       03   00134   60   9   0

       04   00143   60   4   0

       05   00224   60   0   6

       06   00234   20   1   4

       09   01234   1   0   15

       10   01243   10   2   3

       12   02143   15   8   19

       13   02341   30   26   35

       14   10342   20   15   10

Each column supplies 2020 nonconstant rows. Including constant tuples, the first uses 220 distinct five-tuples and the second 161.

The first has T zero and the second has T equal to 360. They use identical data in the old monochromatic blocks. As T is invariant under renaming, relabelling cannot make the two records coincide.

## 28   Reconstructing the same slice twice

Take positions zero and one. Index the rows of H by the colour at position zero and its columns by the colour at position one. Count each distinct tuple of an orbit once and multiply by its weight in section 27. Before adding the constant rows, both certificates give exactly this matrix.

       j / k   0   1   2   3   4   Σ

       0   40   180   120   120   120   580

       1   80   40   80   80   80   360

       2   80   120   0   80   80   360

       3   80   120   80   0   80   360

       4   80   120   80   80   0   360

       Σ   360   580   360   360   360   2020

Add eighty to every diagonal entry. The result is twenty times the outer product of the column (3,2,2,2,2) with the row (2,3,2,2,2). In particular, the original two nonzero diagonal entries of H sum to eighty as predicted by the equal-pair count in section 25.

The checker tests all twenty-five entries for each of the nine remaining pairs as well. It does not rely on an implementation of symmetry reduction.

## 29   An extremum under integer symmetry

In the integer model with constant weight on each orbit, only two orbits contribute to the number T of nonconstant rows seeing exactly three colours. Exhaustion gives representatives 00133 and 00224, of sizes 120 and 60. One can also recover the orbit sizes structurally.

View the tuple as a function. Both repeated values must be fixed points with one extra preimage apiece. If the third value is fixed, the two components of size two may be exchanged, giving stabilizer order two. Otherwise the last point must map to one of the extra preimages. The branches now have different lengths and the stabilizer is trivial.

Thus T is a multiple of sixty. Since S plus twice T equals 800, T is at most 400 and hence at most 360 in the symmetric integer model. Certificate β attains this upper endpoint and α attains zero.

Divisibility here uses equal weights within orbits. We make no divisibility claim for arbitrary graph data.

## 30   What a graph realization would require

Each old rainbow row would come from a specific far vertex choosing a specific rim point of each old colour. The certificates retain only the new colour of the chosen point. Even perfectly correct two-position colour counts could repeatedly use one pair of actual vertices.

Two points in the external neighbourhood of one core vertex already have a common neighbour. They cannot co-occur at a far vertex. A pair of rim points of different old colours in different neighbourhoods can co-occur at most once. The product counts aggregate such restrictions without supplying a decomposition back into individual pairs.

Edges within F impose further constraints. Section 5 holds at far vertices too. The neighbourhood sum of a count is constrained by that vertex's own count. The certificates specify no edges within F and cannot directly test these identities.

## 31   Proofs and independent checks

The entry file P602.lean imports two new modules through its dependency chain. The archive contains all sources and the axiom log. In Tensor602, polar, massOnQ and tensorOnQ prove the bilinear and counting identities. Dividing the latter by 2420 gives the probabilistic interpretation.

In Column602, columnGap and allDead handle column costs and intact rows. The main results in Q602 are gap100, asymmetric, unique451 and overlapAlternative. The result fullNear imposes necessary conditions when every row splits and the count reaches 447.

> **The component exchange in section 18 and the histogram, orbit and witness arguments of sections 21–30 are written derivations and independent computations. They are outside the stated Lean coverage.**

From the extracted directory run sh replay.sh and python check.py. The latter verifies 337 possible gains across 37 unordered column profiles, all orbits and three joint witnesses. No optimization software is required.

## A00   Pair slice for 00123

### Conjugation orbit of size 120

Four successive arrows feed one fixed point. Distance to it distinguishes all positions and the stabilizer is trivial. Both certificates omit this type, but exhaustion must include it.

    |O| = 120 ,    |Stab| = 1 ,    α = 0 ,    β = 0

       j / k   0   1   2   3   4   Σ

       0   6   0   6   6   6   24

       1   0   6   6   6   6   24

       2   6   6   0   6   6   24

       3   6   6   6   0   6   24

       4   6   6   6   6   0   24

       Σ   24   24   24   24   24   120

Each distinct tuple contributes once. There are 4 colours and 1 fixed positions per tuple. The trace 12 multiplied by ten gives the total number of equal pairs.

    10 · 12 = 120 · 1 ,       20 H(0,1) = 120 · 1 · (1−1) .

The cell for both positions fixed has count 0, giving 0 ordered instances. The orbit supplies 0 nonconstant rows to α and 0 to β.

## A01   Pair slice for 00124

### Conjugation orbit of size 120

A chain of length three feeds a fixed point beside an isolated fixed point. Their indegrees differ and they cannot be exchanged. Fixed point counts alone do not classify the orbits.

    |O| = 120 ,    |Stab| = 1 ,    α = 0 ,    β = 0

       j / k   0   1   2   3   4   Σ

       0   6   12   10   10   10   48

       1   0   6   4   4   4   18

       2   4   10   0   2   2   18

       3   4   10   2   0   2   18

       4   4   10   2   2   0   18

       Σ   18   48   18   18   18   120

Each distinct tuple contributes once. There are 4 colours and 2 fixed positions per tuple. The trace 12 multiplied by ten gives the total number of equal pairs.

    10 · 12 = 120 · 1 ,       20 H(0,1) = 120 · 2 · (2−1) .

The cell for both positions fixed has count 12, giving 240 ordered instances. The orbit supplies 0 nonconstant rows to α and 0 to β.

## A02   Pair slice for 00133

### Conjugation orbit of size 120

The two fixed points carry chains of lengths two and one. This is the first source of three-colour rows in section 29. Unit weight adds 120 such rows and 240 equal pairs.

    |O| = 120 ,    |Stab| = 1 ,    α = 0 ,    β = 0

       j / k   0   1   2   3   4   Σ

       0   12   12   8   8   8   48

       1   0   12   2   2   2   18

       2   2   8   0   4   4   18

       3   2   8   4   0   4   18

       4   2   8   4   4   0   18

       Σ   18   48   18   18   18   120

Each distinct tuple contributes once. There are 3 colours and 2 fixed positions per tuple. The trace 24 multiplied by ten gives the total number of equal pairs.

    10 · 24 = 120 · 2 ,       20 H(0,1) = 120 · 2 · (2−1) .

The cell for both positions fixed has count 12, giving 240 ordered instances. The orbit supplies 0 nonconstant rows to α and 0 to β.

## A03   Pair slice for 00134

### Conjugation orbit of size 60

A chain of length two coexists with two isolated fixed points. Only the isolated points are interchangeable. Nine copies in α supply 540 rows, its largest source of single doubles.

    |O| = 60 ,    |Stab| = 2 ,    α = 9 ,    β = 0

       j / k   0   1   2   3   4   Σ

       0   3   18   5   5   5   36

       1   0   3   1   1   1   6

       2   1   5   0   0   0   6

       3   1   5   0   0   0   6

       4   1   5   0   0   0   6

       Σ   6   36   6   6   6   60

Each distinct tuple contributes once. There are 4 colours and 3 fixed positions per tuple. The trace 6 multiplied by ten gives the total number of equal pairs.

    10 · 6 = 60 · 1 ,       20 H(0,1) = 60 · 3 · (3−1) .

The cell for both positions fixed has count 18, giving 360 ordered instances. The orbit supplies 540 nonconstant rows to α and 0 to β.

## A04   Pair slice for 00143

### Conjugation orbit of size 60

Replacing the isolated fixed points of the preceding orbit by a two-cycle retains a stabilizer of order two. It changes the swapped pairs without changing the number of doubles.

    |O| = 60 ,    |Stab| = 2 ,    α = 4 ,    β = 0

       j / k   0   1   2   3   4   Σ

       0   3   0   3   3   3   12

       1   6   3   1   1   1   12

       2   1   3   0   4   4   12

       3   1   3   4   0   4   12

       4   1   3   4   4   0   12

       Σ   12   12   12   12   12   60

Each distinct tuple contributes once. There are 4 colours and 1 fixed positions per tuple. The trace 6 multiplied by ten gives the total number of equal pairs.

    10 · 6 = 60 · 1 ,       20 H(0,1) = 60 · 1 · (1−1) .

The cell for both positions fixed has count 0, giving 0 ordered instances. The orbit supplies 240 nonconstant rows to α and 0 to β.

## A05   Pair slice for 00224

### Conjugation orbit of size 60

The two fixed points with short tails can be interchanged. All three-colour rows in β come from this orbit. Six copies supply 360 rows, attaining the symmetric integer maximum.

    |O| = 60 ,    |Stab| = 2 ,    α = 0 ,    β = 6

       j / k   0   1   2   3   4   Σ

       0   6   18   4   4   4   36

       1   0   6   0   0   0   6

       2   0   4   0   1   1   6

       3   0   4   1   0   1   6

       4   0   4   1   1   0   6

       Σ   6   36   6   6   6   60

Each distinct tuple contributes once. There are 3 colours and 3 fixed positions per tuple. The trace 12 multiplied by ten gives the total number of equal pairs.

    10 · 12 = 60 · 2 ,       20 H(0,1) = 60 · 3 · (3−1) .

The cell for both positions fixed has count 18, giving 360 ordered instances. The orbit supplies 0 nonconstant rows to α and 360 to β.

## A06   Pair slice for 00234

### Conjugation orbit of size 20

Only one of four fixed points has an additional preimage. Choosing that point and its extra preimage fixes the row in five times four ways. Both certificates use this orbit.

    |O| = 20 ,    |Stab| = 6 ,    α = 1 ,    β = 4

       j / k   0   1   2   3   4   Σ

       0   1   12   1   1   1   16

       1   0   1   0   0   0   1

       2   0   1   0   0   0   1

       3   0   1   0   0   0   1

       4   0   1   0   0   0   1

       Σ   1   16   1   1   1   20

Each distinct tuple contributes once. There are 4 colours and 4 fixed positions per tuple. The trace 2 multiplied by ten gives the total number of equal pairs.

    10 · 2 = 20 · 1 ,       20 H(0,1) = 20 · 4 · (4−1) .

The cell for both positions fixed has count 12, giving 240 ordered instances. The orbit supplies 20 nonconstant rows to α and 80 to β.

## A07   Pair slice for 00243

### Conjugation orbit of size 60

A short tail, an isolated fixed point and a two-cycle coexist. Compared with orbit four there is one more fixed point and a different contribution to pairs of fixed positions.

    |O| = 60 ,    |Stab| = 2 ,    α = 0 ,    β = 0

       j / k   0   1   2   3   4   Σ

       0   3   6   5   5   5   24

       1   6   3   0   0   0   9

       2   0   5   0   2   2   9

       3   0   5   2   0   2   9

       4   0   5   2   2   0   9

       Σ   9   24   9   9   9   60

Each distinct tuple contributes once. There are 4 colours and 2 fixed positions per tuple. The trace 6 multiplied by ten gives the total number of equal pairs.

    10 · 6 = 60 · 1 ,       20 H(0,1) = 60 · 2 · (2−1) .

The cell for both positions fixed has count 6, giving 120 ordered instances. The orbit supplies 0 nonconstant rows to α and 0 to β.

## A08   Pair slice for 00342

### Conjugation orbit of size 40

One short tail is disjoint from a three-cycle. Its three rotations preserve the function but reversing its cyclic order does not. The stabilizer has order three.

    |O| = 40 ,    |Stab| = 3 ,    α = 0 ,    β = 0

       j / k   0   1   2   3   4   Σ

       0   2   0   2   2   2   8

       1   0   2   2   2   2   8

       2   2   2   0   2   2   8

       3   2   2   2   0   2   8

       4   2   2   2   2   0   8

       Σ   8   8   8   8   8   40

Each distinct tuple contributes once. There are 4 colours and 1 fixed positions per tuple. The trace 4 multiplied by ten gives the total number of equal pairs.

    10 · 4 = 40 · 1 ,       20 H(0,1) = 40 · 1 · (1−1) .

The cell for both positions fixed has count 0, giving 0 ordered instances. The orbit supplies 0 nonconstant rows to α and 0 to β.

## A09   Pair slice for 01234

### Conjugation orbit of size 1

The identity permutation forms a singleton orbit. It is a five-colour row, distinct from a constant function. All fifteen copies in β contribute to the cell where both positions are fixed.

    |O| = 1 ,    |Stab| = 120 ,    α = 0 ,    β = 15

       j / k   0   1   2   3   4   Σ

       0   0   1   0   0   0   1

       1   0   0   0   0   0   0

       2   0   0   0   0   0   0

       3   0   0   0   0   0   0

       4   0   0   0   0   0   0

       Σ   0   1   0   0   0   1

Each distinct tuple contributes once. There are 5 colours and 5 fixed positions per tuple. The trace 0 multiplied by ten gives the total number of equal pairs.

    10 · 0 = 1 · 0 ,       20 H(0,1) = 1 · 5 · (5−1) .

The cell for both positions fixed has count 1, giving 20 ordered instances. The orbit supplies 0 nonconstant rows to α and 15 to β.

## A10   Pair slice for 01243

### Conjugation orbit of size 10

Swap any pair of positions and fix the other three. The ten choices contribute both to the swapped cell and to the cell where the two positions remain fixed.

    |O| = 10 ,    |Stab| = 12 ,    α = 2 ,    β = 3

       j / k   0   1   2   3   4   Σ

       0   0   3   1   1   1   6

       1   1   0   0   0   0   1

       2   0   1   0   0   0   1

       3   0   1   0   0   0   1

       4   0   1   0   0   0   1

       Σ   1   6   1   1   1   10

Each distinct tuple contributes once. There are 5 colours and 3 fixed positions per tuple. The trace 0 multiplied by ten gives the total number of equal pairs.

    10 · 0 = 10 · 0 ,       20 H(0,1) = 10 · 3 · (3−1) .

The cell for both positions fixed has count 3, giving 60 ordered instances. The orbit supplies 20 nonconstant rows to α and 30 to β.

## A11   Pair slice for 01342

### Conjugation orbit of size 20

Choosing three points and either orientation gives twenty rows. There are two interchangeable isolated points beside the three-cycle. This orbit changes fixed position counts without introducing duplicates.

    |O| = 20 ,    |Stab| = 6 ,    α = 0 ,    β = 0

       j / k   0   1   2   3   4   Σ

       0   0   2   2   2   2   8

       1   0   0   1   1   1   3

       2   1   2   0   0   0   3

       3   1   2   0   0   0   3

       4   1   2   0   0   0   3

       Σ   3   8   3   3   3   20

Each distinct tuple contributes once. There are 5 colours and 2 fixed positions per tuple. The trace 0 multiplied by ten gives the total number of equal pairs.

    10 · 0 = 20 · 0 ,       20 H(0,1) = 20 · 2 · (2−1) .

The cell for both positions fixed has count 2, giving 40 ordered instances. The orbit supplies 0 nonconstant rows to α and 0 to β.

## A12   Pair slice for 02143

### Conjugation orbit of size 15

Choose the unique fixed point and pair off the other four in one of three ways. The swapped cell receives one contribution from every pairing containing that swap.

    |O| = 15 ,    |Stab| = 8 ,    α = 8 ,    β = 19

       j / k   0   1   2   3   4   Σ

       0   0   0   1   1   1   3

       1   3   0   0   0   0   3

       2   0   1   0   1   1   3

       3   0   1   1   0   1   3

       4   0   1   1   1   0   3

       Σ   3   3   3   3   3   15

Each distinct tuple contributes once. There are 5 colours and 1 fixed positions per tuple. The trace 0 multiplied by ten gives the total number of equal pairs.

    10 · 0 = 15 · 0 ,       20 H(0,1) = 15 · 1 · (1−1) .

The cell for both positions fixed has count 0, giving 0 ordered instances. The orbit supplies 120 nonconstant rows to α and 285 to β.

## A13   Pair slice for 02341

### Conjugation orbit of size 30

Choose the unique fixed point and a directed four-cycle. Its 1050 rows in β comprise more than half the nonconstant rows, without contributing an equal pair.

    |O| = 30 ,    |Stab| = 4 ,    α = 26 ,    β = 35

       j / k   0   1   2   3   4   Σ

       0   0   0   2   2   2   6

       1   0   0   2   2   2   6

       2   2   2   0   1   1   6

       3   2   2   1   0   1   6

       4   2   2   1   1   0   6

       Σ   6   6   6   6   6   30

Each distinct tuple contributes once. There are 5 colours and 1 fixed positions per tuple. The trace 0 multiplied by ten gives the total number of equal pairs.

    10 · 0 = 30 · 0 ,       20 H(0,1) = 30 · 1 · (1−1) .

The cell for both positions fixed has count 0, giving 0 ordered instances. The orbit supplies 780 nonconstant rows to α and 1050 to β.

## A14   Pair slice for 10342

### Conjugation orbit of size 20

This fixed-point-free permutation has cycles of lengths two and three. Only their independent rotations preserve it. It contributes swaps but no position keeps its old colour.

    |O| = 20 ,    |Stab| = 6 ,    α = 15 ,    β = 10

       j / k   0   1   2   3   4   Σ

       0   0   0   0   0   0   0

       1   2   0   1   1   1   5

       2   1   0   0   2   2   5

       3   1   0   2   0   2   5

       4   1   0   2   2   0   5

       Σ   5   0   5   5   5   20

Each distinct tuple contributes once. There are 5 colours and 0 fixed positions per tuple. The trace 0 multiplied by ten gives the total number of equal pairs.

    10 · 0 = 20 · 0 ,       20 H(0,1) = 20 · 0 · (0−1) .

The cell for both positions fixed has count 0, giving 0 ordered instances. The orbit supplies 300 nonconstant rows to α and 200 to β.

## A15   Pair slice for 12340

### Conjugation orbit of size 24

Five-cycles form a single permutation orbit of size twenty-four. This cycle belongs to the coordinate map and has no connection to the original graph pentagon.

    |O| = 24 ,    |Stab| = 5 ,    α = 0 ,    β = 0

       j / k   0   1   2   3   4   Σ

       0   0   0   0   0   0   0

       1   0   0   2   2   2   6

       2   2   0   0   2   2   6

       3   2   0   2   0   2   6

       4   2   0   2   2   0   6

       Σ   6   0   6   6   6   24

Each distinct tuple contributes once. There are 5 colours and 0 fixed positions per tuple. The trace 0 multiplied by ten gives the total number of equal pairs.

    10 · 0 = 24 · 0 ,       20 H(0,1) = 24 · 0 · (0−1) .

The cell for both positions fixed has count 0, giving 0 ordered instances. The orbit supplies 0 nonconstant rows to α and 0 to β.

## B1   Endpoints of marginal intervals

The five widths are in lexicographic order. At the upper endpoint g, the table gives dispersion L, net cost c and the counts E, U, V and g of empty, singleton, pair and full marks. These four counts sum to 2420.

       v   L   c   E   U   V   g

       0 0 0 0 11   0   0   0   2420   0   0

       0 0 0 1 10   20   20   200   2020   200   0

       0 0 0 2 9   36   36   360   1700   360   0

       0 0 0 3 8   48   48   480   1460   480   0

       0 0 0 4 7   56   56   560   1300   560   0

       0 0 0 5 6   60   60   600   1220   600   0

       0 0 1 1 9   38   38   380   1660   380   0

       0 0 1 2 8   52   52   520   1380   520   0

       0 0 1 3 7   62   62   620   1180   620   0

       0 0 1 4 6   68   68   680   1060   680   0

    E + U + V + g = 2420 ,       U + 2V + 5g = 2420 .

These rows account for 10 feasible profile and gain pairs. At each downward step add one to each of ten pair counts, subtract three from each singleton count, add six empties and remove one full mark.

The table checks a single column. When all five columns share the rainbow rows, the joint equations of section 23 apply.

## B2   Endpoints of marginal intervals

The five widths are in lexicographic order. At the upper endpoint g, the table gives dispersion L, net cost c and the counts E, U, V and g of empty, singleton, pair and full marks. These four counts sum to 2420.

       v   L   c   E   U   V   g

       0 0 1 5 5   70   70   700   1020   700   0

       0 0 2 2 7   64   64   640   1140   640   0

       0 0 2 3 6   72   72   720   980   720   0

       0 0 2 4 5   76   76   760   900   760   0

       0 0 3 3 5   78   78   780   860   780   0

       0 0 3 4 4   80   80   800   820   800   0

       0 1 1 1 8   54   54   540   1340   540   0

       0 1 1 2 7   66   66   660   1100   660   0

       0 1 1 3 6   74   74   740   940   740   0

       0 1 1 4 5   78   78   780   860   780   0

    E + U + V + g = 2420 ,       U + 2V + 5g = 2420 .

These rows account for 10 feasible profile and gain pairs. At each downward step add one to each of ten pair counts, subtract three from each singleton count, add six empties and remove one full mark.

The table checks a single column. When all five columns share the rainbow rows, the joint equations of section 23 apply.

## B3   Endpoints of marginal intervals

The five widths are in lexicographic order. At the upper endpoint g, the table gives dispersion L, net cost c and the counts E, U, V and g of empty, singleton, pair and full marks. These four counts sum to 2420.

       v   L   c   E   U   V   g

       0 1 2 2 6   76   76   760   900   760   0

       0 1 2 3 5   82   82   820   780   820   0

       0 1 2 4 4   84   84   840   740   840   0

       0 1 3 3 4   86   86   860   700   860   0

       0 2 2 2 5   84   84   840   740   840   0

       0 2 2 3 4   88   88   880   660   880   0

       0 2 3 3 3   90   90   900   620   900   0

       1 1 1 1 7   68   48   560   1360   480   20

       1 1 1 2 6   78   58   660   1160   580   20

       1 1 1 3 5   84   64   720   1040   640   20

    E + U + V + g = 2420 ,       U + 2V + 5g = 2420 .

These rows account for 70 feasible profile and gain pairs. At each downward step add one to each of ten pair counts, subtract three from each singleton count, add six empties and remove one full mark.

The table checks a single column. When all five columns share the rainbow rows, the joint equations of section 23 apply.

## B4   Endpoints of marginal intervals

The five widths are in lexicographic order. At the upper endpoint g, the table gives dispersion L, net cost c and the counts E, U, V and g of empty, singleton, pair and full marks. These four counts sum to 2420.

       v   L   c   E   U   V   g

       1 1 1 4 4   86   66   740   1000   660   20

       1 1 2 2 5   86   66   740   1000   660   20

       1 1 2 3 4   90   70   780   920   700   20

       1 1 3 3 3   92   72   800   880   720   20

       1 2 2 2 4   92   52   680   1180   520   40

       1 2 2 3 3   94   54   700   1140   540   40

       2 2 2 2 3   96   16   480   1700   160   80

    E + U + V + g = 2420 ,       U + 2V + 5g = 2420 .

These rows account for 247 feasible profile and gain pairs. At each downward step add one to each of ten pair counts, subtract three from each singleton count, add six empties and remove one full mark.

The table checks a single column. When all five columns share the rainbow rows, the joint equations of section 23 apply.
