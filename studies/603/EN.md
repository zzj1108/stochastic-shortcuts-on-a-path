# 603　Rim components and a forbidden interval

Zijia Zhang　·　2026-12-23　·　Working paper, not peer reviewed. Directed by the author with research, proof and writing assistance from ChatGPT.

### Neighbourhood constraints at a pentagon

Fix a pentagon in a hypothetical Moore graph of degree 57 and diameter two. Colour each external neighbourhood of a pentagon vertex evenly with five colours, eleven points per colour, preserving colour on rim edges. Count a far vertex as monochromatic if all five of its rim neighbours have one colour.

> **Given one admissible colouring with count at least 536, another at the same pentagon has count 550, 450 or at most 415. At 450 the new monochromatic set lies inside the old one and two distinct old colours each contain a five-vertex rim component.**

An alternative at 450 survived all the earlier pair counts. It needs five neighbours from a ten-point cell. Their disjoint closed neighbourhoods would use fifteen positions, excluding that branch.

## 01   Locations hidden by counting

Study 602 produced two dense integral records with identical second moments. The records retained the size of each intersection of an old and a new colour class and the total co-occurrences of any two such cells at far vertices. They measured many costs of recolouring while forgetting the edges inside a cell.

Here we treat each cell as an induced subgraph. Several points adjacent to one far vertex cannot be adjacent to one another or have another common neighbour in the cell. The two obstructions follow from the absence of triangles and quadrangles.

A rim point has exactly two neighbours in its cell. Its selection at a far vertex therefore occupies a closed neighbourhood of size three. This rowwise condition can eliminate integral witnesses with correct marginals and all the correct pair totals.

We separate the maximum selection in one row from the number of distinct rows attaining that maximum.

## 02   Geometry and notation

Let G be a simple undirected 57-regular graph on 3250 vertices, with adjacency matrix A. Its Moore two-step property takes the following form, where J is the all-ones matrix. Diagonal entries recover the degree. Each distinct pair has a unique path of length one or two.

    A² + A = 56 I + J .

Let R be the external neighbourhood of the pentagon C and F the remaining region. We use sets interchangeably with their indicator functions. The two-step identity gives

    AC = 2C + R ,        AR = 55C + 2R + 5F .

A rim vertex belongs to the outside neighbourhood of exactly one core vertex. Call each such neighbourhood a group. The induced rim graph is two-regular, so all components are cycles. A far vertex has five neighbours on R. Two from one group already share a core neighbour, so exactly one is chosen from each group.

## 03   Why width is integral

Call a rim set U stable when it contains the rim neighbours of all its points. Equivalently it consists of whole rim components. Let h be the restriction of AU to C. At x on the pentagon, the two-step terms through the core give the sum of h at the two adjacent core points. Those through the rim give 2h(x).

    3h(x) + h(x−1) + h(x+1) = |U| .

Subtract the constant solution. If the maximum absolute difference L were positive, at a maximizing point three times L would be at most twice L. Hence h equals |U|/5 everywhere, an integer called the width m.

A nonempty stable set with no proper nonempty stable subset is exactly one component of the induced rim graph. Each component size is consequently a multiple of five. A five-point stable set is connected. A fifteen-point stable set has three possible size partitions.

    15 ,      10 + 5 ,      5 + 5 + 5 .

## 04   A packing inequality for a single row

Fix a stable U and any point y outside it. Let D be the neighbours of y inside U. The following argument does not even require y to lie in the far region. At each x in D take x together with its two neighbours in U.

Two adjacent chosen points would form a triangle with y. A common neighbour in U would close a quadrangle through y. The extra common neighbour cannot be y because y lies outside U. Thus three distinct positions are used for each chosen point and none is reused.

> **For every stable U and exterior point y, three times the size of N(y) intersected with U is at most |U|. A cell of width m occurs at most the floor of 5m/3 times at a far vertex, also subject to the overall limit five.**

This conclusion requires no saturated colouring. Restoration enters later when we apply it to intersections from two colourings.

## 05   The identity used by the kernel

To treat arbitrary sets and equality within one argument, the formal proof avoids an explicit family of neighbourhoods. Write d for the indicator of the selection and u for that of U. Define a coverage count which vanishes outside the set.

    d(x) = A(y,x)u(x) ,       c(x) = d(x) + u(x)(Ad)(x) .

For x in U the points x and y are different. The direct edge indicator plus the number of two-step paths through any intermediate point equals one. Restricting the intermediate point to U cannot increase this sum. Hence the coverage count takes values zero or one.

    Σ c = Σ d + ⟨u,Ad⟩ = Σ d + ⟨Au,d⟩ = 3Σ d .

The last equality uses stability on the rim. Comparing c with u gives the bound. In the equality case the nonnegative difference u minus c has sum zero, forcing pointwise equality everywhere.

## 06   Periodicity at equality

When three times the number selected equals the stable set size, every closed neighbourhood inside it contains exactly one selected point. Write the selection along a cycle as a binary sequence. Each three consecutive values sum to one. Subtract consecutive equations to obtain period three.

    dₖ₋₁ + dₖ + dₖ₊₁ = 1 ,        dₖ₊₃ = dₖ .

Every component length is therefore divisible by three. Section 3 also forces divisibility by five. At equality every component has at least fifteen vertices. At total size fifteen there must be one cycle of length fifteen, with every third point selected.

There is also a proof avoiding a cyclic parametrization. If the fifteen-point set splits into two nonempty stable parts, they must have sizes five and ten. Applying section 4 separately allows at most one plus three selections, strictly less than five.

The formal theorem atomFifteen uses the latter proof, relying on integer widths and the packing inequality without first constructing a cycle isomorphism.

## 07   Distinct tight rows are disjoint

Choose distinct exterior vertices y and w that both attain equality on U. Suppose both select x. Follow its component for three consecutive steps, calling the points x, v, u and r. The absence of triangles ensures that r differs from x.

The row of y cannot select v because v is adjacent to x. Nor can it select u, which is two steps from x through v. The closed neighbourhood at u must contain one selection. Only r remains. The same reasoning forces w to choose r.

Now y and w have two distinct common neighbours x and r, a contradiction. Selections in distinct tight rows are disjoint. This argument uses only a path of length three and the fact that every vertex of U has two rim neighbours.

For nonempty U each tight row uses a third of its vertices. There are therefore at most three tight rows, even when U has several components.

## 08   A sharper cap at width three

Write Uᵢⱼ for an intersection of two rim classes. It is stable and has size 5aᵢⱼ. Write Pᵢ for the old monochromatic block of colour i and P′ⱼ for the new block of colour j. A far vertex belongs to both blocks exactly when all five of its rim neighbours lie in the cell.

    tᵢⱼ = |Pᵢ ∩ P′ⱼ| .

At width one or two no such far vertex fits. At width three every such vertex exhausts the entire closed-neighbourhood capacity of the fifteen-point cell. Section 7 bounds their number by three.

       a   0   1   2   3

       a(a−1)   0   0   2   6

       t max bound   0   0   0   3

The previous factorial bound permitted two and six at widths two and three. Both improvements matter. The first excludes the earlier dense endpoint and the second lowers the all-split ceiling by a further fifteen.

## 09   Returning to colour counts

From now on the first colouring has count at least 536. Restoration in study 593 gives five monochromatic blocks of size 110 and 2420 rainbow rows. Write M for the second count, B for the old monochromatic union and B′ for the new one.

Let qᵢ count the rows of Pᵢ losing monochromaticity and gⱼ the old rainbow rows becoming constant in j. Every row and column of the width matrix sums to eleven. Accounting separately for a new block and the entire union gives

    |P′ⱼ| = gⱼ + Σᵢ tᵢⱼ ,       550 − M = Σᵢ qᵢ − Σⱼ gⱼ .

The pair identity of study 602 bounds gⱼ by twenty times the product of the two smallest entries in its column. Every gained row must choose j at both corresponding positions.

A row containing eleven is intact. All other rows split. The old-block moment inequalities identify split rows exactly with positive qᵢ.

## 10   One multiplicity in an old block

Let r be the multiplicity of new colour j on a row of old block Pᵢ. Write a for the corresponding width. A rim point has ten neighbours in its own old block, giving first sum 50a. The cell never occurs in another old block and occurs at most once on rainbow rows. Its factorial moment is therefore concentrated in this block.

    Σ r = 50a ,        Σ r(r−1) = 20a(a−1) .

Remove the t constant j rows from each equation. Set b equal to a(11−a) and e equal to a(a−1) minus t. On the q newly mixed rows the remaining sums are 5(b+e) and 20e.

For integer r the products (r−1)(r−2) and (r−2)(r−3) are nonnegative. Summing them separately gives two complementary inequalities.

    q ≥ 5b − 5e ,         3q ≥ 10b .

The first uses the retention t explicitly. The second treats intermediate widths independently of that retention.

## 11   Width ten versus width two

A cell of width ten gives five hundred occurrences of its new colour. Each mixed row lacks at least one occurrence among the 550 positions in the block, so q is at most fifty. The complementary cell has width one. Its fifty occurrences are in distinct rows, giving equality.

    a = 10    ⇒    q = 50 .

No complete row survives in a width-two cell. Here b equals eighteen and e equals two. The first row inequality gives q at least eighty. At widths three through eight, b is at least twenty-four and the second inequality gives the same lower bound.

    2 ≤ a ≤ 8    ⇒    q ≥ 80 .

For a width of nine alone the weaker estimate sixty will suffice. With only two positive entries, its partner must be two and the lower bound rises to eighty. This distinction matters when only two rows change.

## 12   Retention within split columns

Call a column split if no cell has width eleven. In such a column the retention t in a cell never exceeds six times its width. Through width seven use the factorial bound. At widths eight to ten use q plus t at most 110.

       a   0   1   2   3   4   5

       t ≤   0   0   0   3   12   20

       a   6   7   8   9   10    

       t ≤   30   30   30   50   60    

The table uses the loss of at least eighty at width seven too. Its entries are upper bounds without a simultaneous attainability claim. Summing the linear bound down a column gives at most six times eleven retained vertices.

If this column contains a zero, its gain also vanishes. The new block has size at most sixty-six, a loss of at least forty-four from 110. One zero suffices and there is no balance assumption on the other entries.

## 13   A positive column containing one

Consider a positive column whose smallest width is one. Write L for the sum of a(11−a) over the column. Since t is bounded by a(a−1), the new block has size at most 110 minus L plus g. Its deficit is therefore at least L minus g.

When at least two entries are one, g is at most twenty. Every entry lies between one and seven. Using a(11−a) at least 3a plus seven gives L at least 68 and deficit at least 48.

With a unique one, the other four entries are at least two and the largest entry is at most four. For integers from one through four a stronger chord bound applies.

    a(11−a) − (6a+4) = (a−1)(4−a) ≥ 0 .

Summing gives L at least 86, while g is at most forty. This column still loses at least forty-six. The subsequent argument needs only that the loss exceed forty-three.

## 14   The only low-deficit profile

For a split column of deficit below forty-four, sections 12 and 13 force every entry to be at least two. Five entries summing to eleven can only be four twos and a three. Write i for the old colour at the unique three.

None of the four width-two cells can retain a monochromatic row. The width-three cell retains at most three. The gain is at most twenty times two times two. Hence

    |P′ⱼ| = tᵢⱼ + gⱼ ≤ 3 + 80 = 83 .

> **Every split column loses at least twenty-seven. At equality there are three retained and eighty gained rows.**

A split column of block size above eighty has at least one monochromatic far vertex in its width-three cell. That cell must be an entire connected component on fifteen vertices. Thus the new block size restricts the internal structure of an old colour class.

## 15   The all-split bound

Suppose all old classes split. A column containing eleven would fill the corresponding row as well, contradicting the hypothesis. Consequently every new colour comes from a split column and every block has at most eighty-three monochromatic far vertices.

    M ≤ 5·83 = 415 .

Equality requires all columns to reach eighty-three. Each new block then has three retained and eighty gained rows. The two monochromatic sets intersect in just fifteen vertices, while four hundred vertices of the new set come from old rainbow rows.

If even one column departs from the low-deficit profile, sections 12 and 13 give it a ceiling of sixty-six. Even with the other four blocks at eighty-three, the total is only 398. In particular, throughout the range 401 to 415 every column has the low-deficit profile in the all-split case.

## 16   Classification with an intact row

With an intact row, every column has a zero and there are no gains. Let h count the split rows. Each such row loses at least fifty vertices by study 602. For M at least 401 the loss is at most 149, so h is at most two.

Delete intact rows and their matched columns. The remaining square still has row and column sums eleven. The case h equal to one is impossible. Zero means only a relabelling. At h equal to two, one integer m determines the remaining square.

           j   k

       i   m   11−m

       l   11−m   m

Interchange the two columns to take m between one and five. If m is at least two, each row contains a width from two through five. Section 11 costs at least eighty in each row, exceeding 149 together. Thus m is one. Each row loses exactly fifty.

    M ∈ {450, 550}      (M ≥ 401, h < 5) .

## 17   The resulting forbidden interval

> **Keep the pentagon fixed and assume the first count is at least 536. If the second admissible count M exceeds 415, then M is 450 or 550. At 450 the new monochromatic set is a proper subset of the old. At 550 a unique relabelling relates the two colourings.**

Combine sections 15 and 16. Absence of gains means the finite set difference has size zero, which gives pointwise inclusion. In the full-retention case each intact row matches one column, giving a bijection from old colours to new.

Study 602 left open the possibility of retaining only fifty old points at 450. This possibility is now excluded. The earlier integral examples still have the prescribed second moments. They fail the finer single-neighbourhood restriction.

The bound 415 assumes a saturated reference. It cannot simply replace the bound 535 in the earlier dichotomy for an arbitrary single colouring.

## 18   Exchanging two five-point components

At M equal to 450 the two width-one cells are pentagons in two distinct old colours. Relabel the new colours by the two large cells. The entire change then exchanges the colours on those pentagons.

The converse also holds. In a saturated reference choose one five-point component from each of two different old classes. Each occupies one vertex in every group, so exchanging colours preserves all group counts of eleven. All rim edges stay within their components and preserve colour.

The resulting matrix has three intact rows and a width-ten cell in each remaining row. It has no gains and loses fifty in each of two rows. Thus the second count is exactly 450.

This equivalence concerns a graph already carrying the reference. It supplies no Moore graph and gives no assurance that any designated pentagon has two such rim components.

## 19   Counts from 401 through 415

In this range section 16 excludes an intact row. Section 15 forces a three and four twos per column. The row sums of eleven give exactly one three in each row as well. Relabel to place all five threes on the diagonal.

    A₀ = 2 J₅ + I₅ ,       |P′ᵢ| = gᵢ + tᵢᵢ .

Each new colour gains at most eighty vertices from the old rainbow region. Total retention is at least M minus 400. Each used diagonal must be a fifteen-vertex component and contributes at most three. If b counts old colours having such a component, then

    M ≤ 400 + 3b .

       M   401–403   404–406   407–409   410–412   413–415

       b ≥   1   2   3   4   5

At the top three counts every old colour needs such a component. Four blocks of size eighty-three supply only 332 points, forcing the omitted block above eighty.

## 20   A test on the reference alone

Suppose at most one old colour has a five-point component and no old colour has a fifteen-point component. For another admissible colouring at the same pentagon, even without knowing the intersection matrix, there is a threshold determined by the reference alone.

> **Under these additional hypotheses a count of at least 401 forces 550 and agreement up to a colour permutation.**

Apply section 17 first. Count 450 requires two different old classes containing pentagons, contrary to the first hypothesis. Counts between 401 and 415 require at least one fifteen-point component by section 19, contrary to the second. Only saturation survives.

The number 401 here counts monochromatic far vertices. The same number arose earlier for a different quantity, the size of an independent set. Applying this corollary to the latter problem would require a separate reduction.

## 21   From cycle lengths to position labels

To count candidate tuples in a stable set, first renumber the groups. Adjacent rim points cannot lie in the same group, since that would make a triangle with the common core point. Nor can their two core points be consecutive on the pentagon, since that would make a quadrangle.

Rim edges therefore join groups two steps apart in the original pentagon. The two rim neighbours of one point cannot belong to the same group, as they would share both that point and a core neighbour. There is one neighbour in each eligible group.

Renumber by advancing two steps at a time around the original pentagon. Edges from each group to the next now form a perfect matching, still perfect on any stable set. Following the five matchings once gives a permutation π on the m positions of the first group.

Each cycle of length d in π corresponds to a rim component of length 5d. The possible component types at width m are described by partitions of m.

## 22   Ten forbidden matchings

Label the m positions in group zero and transport the labels through the first four matchings. The steps from group zero through group four preserve the label. Only the step from group four to group zero applies π.

A far vertex chooses one point per group. Two selections cannot be adjacent along a rim cycle or be two steps apart on it. For each i below j exactly one matching between those groups is forbidden. In terms of selected labels x the excluded equalities are

    xⱼ = xᵢ       (j−i = 1, 2) ,

    xⱼ = π⁻¹(xᵢ)       (j−i = 3, 4) .

In the second case moving forward one or two steps from j reaches i, crossing the last matching once. That explains the inverse.

An admissible tuple remains only a candidate. Different far vertices cannot use the same pair of specific positions. Their simultaneous use needs additional checks.

## 23   Integer shifts in inclusion and exclusion

Select any subset E of the ten forbidden pairs and temporarily impose all its equalities. Regard them as edges on the five positions. Orient from smaller to larger and assign exponent zero or minus one. Reverse traversal negates the exponent.

Root each connected component and propagate the exponents along a spanning tree. Given root label u, the label at position i is π to the power hᵢ applied to u, with hᵢ the sum of exponents on its tree path.

    xᵢ = π^(hᵢ)(u) .

Each remaining edge requires u to be fixed by a power of π. Take d to be the greatest common divisor of the resulting exponent discrepancies. The requirement is exactly that π to power d fix u. Integer combinations of the exponents still fix the point and conversely every exponent is a multiple of d.

Use d equal to zero if every discrepancy vanishes. Such a component allows all m root labels. Separate components impose no mutual restrictions and may choose the same label.

## 24   Two fixed-point statistics suffice

A fundamental circuit consists of a simple tree path and one extra edge, so it has length at most five. Regard the groups as residues modulo five. Each shortest signed step along an edge has magnitude at most two. The total around a circuit is a multiple of five of magnitude at most ten.

Dividing by five gives the signed winding count and recovers the exponent discrepancy up to orientation. The only nonzero possibilities for its greatest common divisor are one and two.

    f = |Fix(π)| ,       g = |Fix(π²)| .

Here unsubscripted g means the second fixed-point statistic. It equals the number of ones plus twice the number of twos in the partition. Nonzero winding requires at least three positions. Five positions cannot accommodate two disjoint components of that kind.

Each edge set therefore contributes a power of m, possibly multiplied by just one of f or g. Terms in f squared or f times g cannot occur.

## 25   The inclusion and exclusion ledger

Group the edge sets by cardinality k. Each column counts occurrences of the indicated monomial before signs. The sum across a row must equal the binomial coefficient for choosing k edges out of ten.

       k   m⁵   m⁴   m³   m²   m   m²f   mf   f   g

       0   1   0   0   0   0   0   0   0   0

       1   0   10   0   0   0   0   0   0   0

       2   0   0   45   0   0   0   0   0   0

       3   0   0   5   110   0   5   0   0   0

       4   0   0   0   40   125   0   45   0   0

       5   0   0   0   5   100   0   25   121   1

       6   0   0   0   0   35   0   5   170   0

       7   0   0   0   0   5   0   0   115   0

       8   0   0   0   0   0   0   0   45   0

       9   0   0   0   0   0   0   0   10   0

       10   0   0   0   0   0   0   0   1   0

At three edges there are ten triangles. Five have winding zero and five wind once. The other 110 edge sets are forests with two components.

The only g term comes from taking all five steps of length two in a consistent direction. Any added chord introduces another winding restriction.

## 26   The transversal polynomial

Add the even layers of section 25 and subtract the odd ones. The result N counts ways to choose one point in every group of the stable set while avoiding all forbidden pairs. Groups are labelled and each candidate is counted once.

    N = m⁵ − 10m⁴ + 40m³ − 75m² + 55m

    − 5(m−2)(m−3)f − g .

For the identity permutation both f and g are m. All chosen labels must then be distinct. The expression reduces as expected to the falling factorial of order five, as is also seen by expansion.

    N(m,m,m) = m(m−1)(m−2)(m−3)(m−4) .

At width three the coefficient of f disappears, leaving three minus g. One fifteen-cycle gives three candidates. A ten-cycle plus a pentagon or three pentagons gives g equal to three and no candidates. This checks the earlier propagation argument by a different method.

## 27   Counting four positions instead

When enumerating independently, a final total alone makes it hard to tell whether an error arose in transporting the matchings or excluding the last pair. We therefore record prefix counts. The first three consecutive groups must have distinct labels. Their successive counts are

    N₁ = m ,      N₂ = m(m−1) ,      N₃ = m(m−1)(m−2) .

After deleting any one position, six forbidden matchings remain on the other four. Applying the propagation rule of section 23 to the 64 edge sets gives

    N₄ = m⁴ − 6m³ + 13m² − 10m − 2(m−2)f .

There is no g term because four edges of step size at most two cannot wind twice. For the width-three split into ten plus five, N₄ is four while N vanishes. Four groups can be filled in four ways, yet none extends to the fifth.

The checker verifies the coefficients for all five deletions and tests one fixed prefix numerically by direct enumeration.

## 28   Completion counts for a prescribed pair

Fix specific positions from different groups. If they belong to the forbidden matching, no candidate can contain them together. Otherwise call them an available pair e. Write D(e) for the number of candidate extensions. Each of the ten group pairs supplies m squared minus m available pairs.

    Σ D(e) = 10N ,        W = Σ D(e)² .

The first identity counts the ten pairs in each candidate. The second quantity counts ordered pairs of candidates with a distinguished shared available pair. If two candidates agree in r positions they are counted once for each two-element subset of those r positions.

    W − 10N = Σ(D(e)(D(e)−1)) .

Subtracting the diagonal gives a weighted count of conflicts between different candidates. It need not equal the number of conflicting pairs because two candidates may agree at more than two positions. The appendix keeps this statistic along with the global count.

## 29   A contrast at width four

The number of extensions of an available pair depends on the component structure. Here are all five partitions at width four. Multiply a part by five for its actual cycle length. Z counts available pairs with no extension.

       type   N₄   N   Z   min D   max D   W

       1 1 1 1   24   0   120   0   0   0

       1 1 2   32   20   10   0   4   440

       1 3   36   33   0   2   5   1050

       2 2   40   40   0   2   6   1600

       4   40   44   0   2   6   1800

Two ten-cycles and a single twenty-cycle have the same total on any four positions and the same minimum and maximum completion counts. Adding the fifth position yields totals differing by four. The difference comes exactly from the fixed points of π squared.

The second row also shows that twenty candidates may still leave ten available pairs uncovered. A sufficiently large number of candidates alone cannot certify a prescribed decomposition.

## 30   Resolution at width eleven

An old colour has width eleven with 56 possible component partitions. The polynomial takes only 31 distinct values. Its minimum is 55440, attained by eleven pentagons. Its maximum is 59411, attained by partitions without pentagons or ten-cycles.

Consider the six maximizing types. Their component sizes differ while both fixed-point statistics vanish. Direct enumeration gives the same minimum completion count 527, maximum 657 and square sum 321834150 for each.

       m   f   g   partitions

       11   0   0   3 3 5   /   3 4 4   /   3 8

       11   0   0   4 7   /   5 6   /   11

A saturated old block uses only 110 candidates. Nothing here guarantees that an individual candidate extends to a graph. What the calculation establishes is that the total and these three local statistics cannot distinguish the six component structures.

## 31   Independent computation and the atlas

The computation has two routes. The first traverses all 1024 subsets of the ten forbidden edges, propagating integer shifts to recover the coefficient ledger. The second constructs cycles from each partition, marks forbidden pairs at distance one or two and enumerates one group at a time by maintaining the remaining labels.

Each complete candidate contributes once to each of ten pair tables. Every table must sum to N and vanish at every forbidden pair. The allowed entries give the minimum, maximum, zero count and square sum. Section 26 checks the total and section 27 checks the prefix count.

The atlas is sorted by width and then lexicographically. At width one no available pairs exist, so both extrema use zero as a placeholder. Subtotals are checks on the computation. They count each partition once without weighting by the number of labellings.

## 32   Scope of formal verification

Packing603 derives coverage, equality propagation and the three-row cap from the two-step axiom. Boundary603 combines these with intersection counts and bounds the all-split and intact cases. Q603 defines indecomposable stable sets and proves the component criteria.

> **The main entry points are localFork, isolated, twoFive, regularBand, anyAtom, allAtoms and rigidityByComponents. In Lean, components are minimal nonempty stable sets. The cycle terminology uses the elementary structure of a finite two-regular simple graph.**

The converse exchange in section 18, intermediate entries of the table in section 19 and the transversal arguments of sections 21–31 are written or computational results. The Lean theorems do not assume them.

Use Lean 4.19.0 with sh replay.sh in the extracted archive. Run python check.py to verify the independent enumeration and data. Existence of the hypothesized graph is left undecided.

## Table 01   Transversals at width 1

### Partitions 1 through 1 of 1

Each row describes a decomposition of 5 rim points. There are 10 cross-group pairs and 10 forbidden matches. The range of D uses the other 0 pairs. Z counts those without a completion.

       type   f   g   N₄   N   D   Z   W

       1   1   1   0   0   0–0   0   0

    Σ N = 0 ,      Σ W = 0 ,      Σ (W−10N) = 0 .

For the last partition, 1, start from the constant term at the given width and subtract the two fixed-point contributions.

    11 − 10 − 1 = 0 .

This type gives 0 prefixes of length three and 0 of length four. Its extension counts take 0 distinct values and sum to 0, counting each candidate ten times.

## Table 02   Transversals at width 2

### Partitions 1 through 2 of 2

Each row describes a decomposition of 10 rim points. There are 40 cross-group pairs and 20 forbidden matches. The range of D uses the other 20 pairs. Z counts those without a completion.

       type   f   g   N₄   N   D   Z   W

       1 1   2   2   0   0   0–0   20   0

       2   0   2   0   0   0–0   20   0

    Σ N = 0 ,      Σ W = 0 ,      Σ (W−10N) = 0 .

For the last partition, 2, start from the constant term at the given width and subtract the two fixed-point contributions.

    2 − 0 − 2 = 0 .

This type gives 0 prefixes of length three and 0 of length four. Its extension counts take 1 distinct values and sum to 0, counting each candidate ten times.

## Table 03   Transversals at width 3

### Partitions 1 through 3 of 3

Each row describes a decomposition of 15 rim points. There are 90 cross-group pairs and 30 forbidden matches. The range of D uses the other 60 pairs. Z counts those without a completion.

       type   f   g   N₄   N   D   Z   W

       1 1 1   3   3   0   0   0–0   60   0

       1 2   1   3   4   0   0–0   60   0

       3   0   0   6   3   0–1   30   30

    Σ N = 3 ,      Σ W = 30 ,      Σ (W−10N) = 0 .

For the last partition, 3, start from the constant term at the given width and subtract the two fixed-point contributions.

    3 − 0 − 0 = 3 .

This type gives 6 prefixes of length three and 6 of length four. Its extension counts take 2 distinct values and sum to 30, counting each candidate ten times.

## Table 04   Transversals at width 4

### Partitions 1 through 5 of 5

Each row describes a decomposition of 20 rim points. There are 160 cross-group pairs and 40 forbidden matches. The range of D uses the other 120 pairs. Z counts those without a completion.

       type   f   g   N₄   N   D   Z   W

       1 1 1 1   4   4   24   0   0–0   120   0

       1 1 2   2   4   32   20   0–4   10   440

       1 3   1   1   36   33   2–5   0   1050

       2 2   0   4   40   40   2–6   0   1600

       4   0   0   40   44   2–6   0   1800

    Σ N = 137 ,      Σ W = 4890 ,      Σ (W−10N) = 3520 .

For the last partition, 4, start from the constant term at the given width and subtract the two fixed-point contributions.

    44 − 0 − 0 = 44 .

This type gives 24 prefixes of length three and 40 of length four. Its extension counts take 4 distinct values and sum to 440, counting each candidate ten times.

## Table 05   Transversals at width 5

### Partitions 1 through 7 of 7

Each row describes a decomposition of 25 rim points. There are 250 cross-group pairs and 50 forbidden matches. The range of D uses the other 200 pairs. Z counts those without a completion.

       type   f   g   N₄   N   D   Z   W

       1 1 1 1 1   5   5   120   120   6–6   0   7200

       1 1 1 2   3   5   132   180   6–18   0   17520

       1 1 3   2   2   138   213   6–19   0   24420

       1 2 2   1   5   144   240   10–20   0   30720

       1 4   1   1   144   244   10–20   0   31640

       2 3   0   2   150   273   11–21   0   39120

       5   0   0   150   275   11–21   0   39600

    Σ N = 1545 ,      Σ W = 190220 ,      Σ (W−10N) = 174770 .

For the last partition, 5, start from the constant term at the given width and subtract the two fixed-point contributions.

    275 − 0 − 0 = 275 .

This type gives 60 prefixes of length three and 150 of length four. Its extension counts take 5 distinct values and sum to 2750, counting each candidate ten times.

## Table 06   Transversals at width 6

### Partitions 1 through 5 of 11

Each row describes a decomposition of 30 rim points. There are 360 cross-group pairs and 60 forbidden matches. The range of D uses the other 300 pairs. Z counts those without a completion.

       type   f   g   N₄   N   D   Z   W

       1 1 1 1 1 1   6   6   360   720   24–24   0   172800

       1 1 1 1 2   4   6   376   840   24–48   0   241440

       1 1 1 3   3   3   384   903   24–49   0   280380

       1 1 2 2   2   6   392   960   24–50   0   316640

       1 1 4   2   2   392   964   24–50   0   319560

    Σ N = 4387 ,      Σ W = 1330820 ,      Σ (W−10N) = 1286950 .

For the last partition, 1 1 4, start from the constant term at the given width and subtract the two fixed-point contributions.

    1086 − 120 − 2 = 964 .

This type gives 120 prefixes of length three and 392 of length four. Its extension counts take 9 distinct values and sum to 9640, counting each candidate ten times.

## Table 07   Transversals at width 6

### Partitions 6 through 11 of 11

Each row describes a decomposition of 30 rim points. There are 360 cross-group pairs and 60 forbidden matches. The range of D uses the other 300 pairs. Z counts those without a completion.

       type   f   g   N₄   N   D   Z   W

       1 2 3   1   3   400   1023   30–51   0   358920

       1 5   1   1   400   1025   30–51   0   360400

       2 2 2   0   6   408   1080   32–52   0   398400

       2 4   0   2   408   1084   32–52   0   401400

       3 3   0   0   408   1086   32–52   0   402900

       6   0   0   408   1086   32–52   0   402900

    Σ N = 6384 ,      Σ W = 2324920 ,      Σ (W−10N) = 2261080 .

For the last partition, 6, start from the constant term at the given width and subtract the two fixed-point contributions.

    1086 − 0 − 0 = 1086 .

This type gives 120 prefixes of length three and 408 of length four. Its extension counts take 6 distinct values and sum to 10860, counting each candidate ten times.

## Table 08   Transversals at width 7

### Partitions 1 through 7 of 15

Each row describes a decomposition of 35 rim points. There are 490 cross-group pairs and 70 forbidden matches. The range of D uses the other 420 pairs. Z counts those without a completion.

       type   f   g   N₄   N   D   Z   W

       1 1 1 1 1 1 1   7   7   840   2520   60–60   0   1512000

       1 1 1 1 1 2   5   7   860   2720   60–100   0   1780400

       1 1 1 1 3   4   4   870   2823   60–101   0   1924170

       1 1 1 2 2   3   7   880   2920   60–102   0   2060560

       1 1 1 4   3   3   880   2924   60–102   0   2067480

       1 1 2 3   2   4   890   3023   60–103   0   2210270

       1 1 5   2   2   890   3025   60–103   0   2213750

    Σ N = 19955 ,      Σ W = 13768630 ,      Σ (W−10N) = 13569080 .

For the last partition, 1 1 5, start from the constant term at the given width and subtract the two fixed-point contributions.

    3227 − 200 − 2 = 3025 .

This type gives 210 prefixes of length three and 890 of length four. Its extension counts take 10 distinct values and sum to 30250, counting each candidate ten times.

## Table 09   Transversals at width 7

### Partitions 8 through 15 of 15

Each row describes a decomposition of 35 rim points. There are 490 cross-group pairs and 70 forbidden matches. The range of D uses the other 420 pairs. Z counts those without a completion.

       type   f   g   N₄   N   D   Z   W

       1 2 2 2   1   7   900   3120   68–104   0   2352480

       1 2 4   1   3   900   3124   68–104   0   2359480

       1 3 3   1   1   900   3126   68–104   0   2362980

       1 6   1   1   900   3126   68–104   0   2362980

       2 2 3   0   4   910   3223   71–105   0   2508130

       2 5   0   2   910   3225   71–105   0   2511650

       3 4   0   0   910   3227   71–105   0   2515170

       7   0   0   910   3227   71–105   0   2515170

    Σ N = 25398 ,      Σ W = 19488040 ,      Σ (W−10N) = 19234060 .

For the last partition, 7, start from the constant term at the given width and subtract the two fixed-point contributions.

    3227 − 0 − 0 = 3227 .

This type gives 210 prefixes of length three and 910 of length four. Its extension counts take 6 distinct values and sum to 32270, counting each candidate ten times.

## Table 10   Transversals at width 8

### Partitions 1 through 7 of 22

Each row describes a decomposition of 40 rim points. There are 640 cross-group pairs and 80 forbidden matches. The range of D uses the other 560 pairs. Z counts those without a completion.

       type   f   g   N₄   N   D   Z   W

       1 1 1 1 1 1 1 1   8   8   1680   6720   120–120   0   8064000

       1 1 1 1 1 1 2   6   8   1704   7020   120–180   0   8844600

       1 1 1 1 1 3   5   5   1716   7173   120–181   0   9252030

       1 1 1 1 2 2   4   8   1728   7320   120–182   0   9643680

       1 1 1 1 4   4   4   1728   7324   120–182   0   9657320

       1 1 1 2 3   3   5   1740   7473   120–183   0   10060410

       1 1 1 5   3   3   1740   7475   120–183   0   10067250

    Σ N = 50505 ,      Σ W = 65589290 ,      Σ (W−10N) = 65084240 .

For the last partition, 1 1 1 5, start from the constant term at the given width and subtract the two fixed-point contributions.

    7928 − 450 − 3 = 7475 .

This type gives 336 prefixes of length three and 1740 of length four. Its extension counts take 10 distinct values and sum to 74750, counting each candidate ten times.

## Table 11   Transversals at width 8

### Partitions 8 through 14 of 22

Each row describes a decomposition of 40 rim points. There are 640 cross-group pairs and 80 forbidden matches. The range of D uses the other 560 pairs. Z counts those without a completion.

       type   f   g   N₄   N   D   Z   W

       1 1 2 2 2   2   8   1752   7620   120–184   0   10461240

       1 1 2 4   2   4   1752   7624   120–184   0   10474960

       1 1 3 3   2   2   1752   7626   120–184   0   10481820

       1 1 6   2   2   1752   7626   120–184   0   10481820

       1 2 2 3   1   5   1764   7773   130–185   0   10887270

       1 2 5   1   3   1764   7775   130–185   0   10894150

       1 3 4   1   1   1764   7777   130–185   0   10901030

    Σ N = 53821 ,      Σ W = 74582290 ,      Σ (W−10N) = 74044080 .

For the last partition, 1 3 4, start from the constant term at the given width and subtract the two fixed-point contributions.

    7928 − 150 − 1 = 7777 .

This type gives 336 prefixes of length three and 1764 of length four. Its extension counts take 7 distinct values and sum to 77770, counting each candidate ten times.

## Table 12   Transversals at width 8

### Partitions 15 through 22 of 22

Each row describes a decomposition of 40 rim points. There are 640 cross-group pairs and 80 forbidden matches. The range of D uses the other 560 pairs. Z counts those without a completion.

       type   f   g   N₄   N   D   Z   W

       1 7   1   1   1764   7777   130–185   0   10901030

       2 2 2 2   0   8   1776   7920   134–186   0   11297280

       2 2 4   0   4   1776   7924   134–186   0   11311080

       2 3 3   0   2   1776   7926   134–186   0   11317980

       2 6   0   2   1776   7926   134–186   0   11317980

       3 5   0   0   1776   7928   134–186   0   11324880

       4 4   0   0   1776   7928   134–186   0   11324880

       8   0   0   1776   7928   134–186   0   11324880

    Σ N = 63257 ,      Σ W = 90119990 ,      Σ (W−10N) = 89487420 .

For the last partition, 8, start from the constant term at the given width and subtract the two fixed-point contributions.

    7928 − 0 − 0 = 7928 .

This type gives 336 prefixes of length three and 1776 of length four. Its extension counts take 6 distinct values and sum to 79280, counting each candidate ten times.

## Table 13   Transversals at width 9

### Partitions 1 through 10 of 30

Each row describes a decomposition of 45 rim points. There are 810 cross-group pairs and 90 forbidden matches. The range of D uses the other 720 pairs. Z counts those without a completion.

       type   f   g   N₄   N   D   Z   W

       1 1 1 1 1 1 1 1 1   9   9   3024   15120   210–210   0   31752000

       1 1 1 1 1 1 1 2   7   9   3052   15540   210–294   0   33630240

       1 1 1 1 1 1 3   6   6   3066   15753   210–295   0   34597200

       1 1 1 1 1 2 2   5   9   3080   15960   210–296   0   35535200

       1 1 1 1 1 4   5   5   3080   15964   210–296   0   35559000

       1 1 1 1 2 3   4   6   3094   16173   210–297   0   36515580

       1 1 1 1 5   4   4   3094   16175   210–297   0   36527500

       1 1 1 2 2 2   3   9   3108   16380   210–298   0   37466880

       1 1 1 2 4   3   5   3108   16384   210–298   0   37490760

       1 1 1 3 3   3   3   3108   16386   210–298   0   37502700

    Σ N = 159835 ,      Σ W = 356577060 ,      Σ (W−10N) = 354978710 .

For the last partition, 1 1 1 3 3, start from the constant term at the given width and subtract the two fixed-point contributions.

    17019 − 630 − 3 = 16386 .

This type gives 504 prefixes of length three and 3108 of length four. Its extension counts take 10 distinct values and sum to 163860, counting each candidate ten times.

## Table 14   Transversals at width 9

### Partitions 11 through 20 of 30

Each row describes a decomposition of 45 rim points. There are 810 cross-group pairs and 90 forbidden matches. The range of D uses the other 720 pairs. Z counts those without a completion.

       type   f   g   N₄   N   D   Z   W

       1 1 1 6   3   3   3108   16386   210–298   0   37502700

       1 1 2 2 3   2   6   3122   16593   210–299   0   38460680

       1 1 2 5   2   4   3122   16595   210–299   0   38472640

       1 1 3 4   2   2   3122   16597   210–299   0   38484600

       1 1 7   2   2   3122   16597   210–299   0   38484600

       1 2 2 2 2   1   9   3136   16800   222–300   0   39425280

       1 2 2 4   1   5   3136   16804   222–300   0   39449240

       1 2 3 3   1   3   3136   16806   222–300   0   39461220

       1 2 6   1   3   3136   16806   222–300   0   39461220

       1 3 5   1   1   3136   16808   222–300   0   39473200

    Σ N = 166792 ,      Σ W = 388675380 ,      Σ (W−10N) = 387007460 .

For the last partition, 1 3 5, start from the constant term at the given width and subtract the two fixed-point contributions.

    17019 − 210 − 1 = 16808 .

This type gives 504 prefixes of length three and 3136 of length four. Its extension counts take 7 distinct values and sum to 168080, counting each candidate ten times.

## Table 15   Transversals at width 9

### Partitions 21 through 30 of 30

Each row describes a decomposition of 45 rim points. There are 810 cross-group pairs and 90 forbidden matches. The range of D uses the other 720 pairs. Z counts those without a completion.

       type   f   g   N₄   N   D   Z   W

       1 4 4   1   1   3136   16808   222–300   0   39473200

       1 8   1   1   3136   16808   222–300   0   39473200

       2 2 2 3   0   6   3150   17013   227–301   0   40432500

       2 2 5   0   4   3150   17015   227–301   0   40444500

       2 3 4   0   2   3150   17017   227–301   0   40456500

       2 7   0   2   3150   17017   227–301   0   40456500

       3 3 3   0   0   3150   17019   227–301   0   40468500

       3 6   0   0   3150   17019   227–301   0   40468500

       4 5   0   0   3150   17019   227–301   0   40468500

       9   0   0   3150   17019   227–301   0   40468500

    Σ N = 169754 ,      Σ W = 402610400 ,      Σ (W−10N) = 400912860 .

For the last partition, 9, start from the constant term at the given width and subtract the two fixed-point contributions.

    17019 − 0 − 0 = 17019 .

This type gives 504 prefixes of length three and 3150 of length four. Its extension counts take 6 distinct values and sum to 170190, counting each candidate ten times.

## Table 16   Transversals at width 10

### Partitions 1 through 8 of 42

Each row describes a decomposition of 50 rim points. There are 1000 cross-group pairs and 100 forbidden matches. The range of D uses the other 900 pairs. Z counts those without a completion.

       type   f   g   N₄   N   D   Z   W

       1 1 1 1 1 1 1 1 1 1   10   10   5040   30240   336–336   0   101606400

       1 1 1 1 1 1 1 1 2   8   10   5072   30800   336–448   0   105566720

       1 1 1 1 1 1 1 3   7   7   5088   31083   336–449   0   107589120

       1 1 1 1 1 1 2 2   6   10   5104   31360   336–450   0   109563520

       1 1 1 1 1 1 4   6   6   5104   31364   336–450   0   109601640

       1 1 1 1 1 2 3   5   7   5120   31643   336–451   0   111604220

       1 1 1 1 1 5   5   5   5120   31645   336–451   0   111623300

       1 1 1 1 2 2 2   4   10   5136   31920   336–452   0   113596800

    Σ N = 250055 ,      Σ W = 870751720 ,      Σ (W−10N) = 868251170 .

For the last partition, 1 1 1 1 2 2 2, start from the constant term at the given width and subtract the two fixed-point contributions.

    33050 − 1120 − 10 = 31920 .

This type gives 720 prefixes of length three and 5136 of length four. Its extension counts take 8 distinct values and sum to 319200, counting each candidate ten times.

## Table 17   Transversals at width 10

### Partitions 9 through 16 of 42

Each row describes a decomposition of 50 rim points. There are 1000 cross-group pairs and 100 forbidden matches. The range of D uses the other 900 pairs. Z counts those without a completion.

       type   f   g   N₄   N   D   Z   W

       1 1 1 1 2 4   4   6   5136   31924   336–452   0   113635000

       1 1 1 1 3 3   4   4   5136   31926   336–452   0   113654100

       1 1 1 1 6   4   4   5136   31926   336–452   0   113654100

       1 1 1 2 2 3   3   7   5152   32203   336–453   0   115655800

       1 1 1 2 5   3   5   5152   32205   336–453   0   115674920

       1 1 1 3 4   3   3   5152   32207   336–453   0   115694040

       1 1 1 7   3   3   5152   32207   336–453   0   115694040

       1 1 2 2 2 2   2   10   5168   32480   336–454   0   117666560

    Σ N = 257078 ,      Σ W = 921328560 ,      Σ (W−10N) = 918757780 .

For the last partition, 1 1 2 2 2 2, start from the constant term at the given width and subtract the two fixed-point contributions.

    33050 − 560 − 10 = 32480 .

This type gives 720 prefixes of length three and 5168 of length four. Its extension counts take 8 distinct values and sum to 324800, counting each candidate ten times.

## Table 18   Transversals at width 10

### Partitions 17 through 25 of 42

Each row describes a decomposition of 50 rim points. There are 1000 cross-group pairs and 100 forbidden matches. The range of D uses the other 900 pairs. Z counts those without a completion.

       type   f   g   N₄   N   D   Z   W

       1 1 2 2 4   2   6   5168   32484   336–454   0   117704840

       1 1 2 3 3   2   4   5168   32486   336–454   0   117723980

       1 1 2 6   2   4   5168   32486   336–454   0   117723980

       1 1 3 5   2   2   5168   32488   336–454   0   117743120

       1 1 4 4   2   2   5168   32488   336–454   0   117743120

       1 1 8   2   2   5168   32488   336–454   0   117743120

       1 2 2 2 3   1   7   5184   32763   350–455   0   119743860

       1 2 2 5   1   5   5184   32765   350–455   0   119763020

       1 2 3 4   1   3   5184   32767   350–455   0   119782180

    Σ N = 293215 ,      Σ W = 1065671220 ,      Σ (W−10N) = 1062739070 .

For the last partition, 1 2 3 4, start from the constant term at the given width and subtract the two fixed-point contributions.

    33050 − 280 − 3 = 32767 .

This type gives 720 prefixes of length three and 5184 of length four. Its extension counts take 8 distinct values and sum to 327670, counting each candidate ten times.

## Table 19   Transversals at width 10

### Partitions 26 through 33 of 42

Each row describes a decomposition of 50 rim points. There are 1000 cross-group pairs and 100 forbidden matches. The range of D uses the other 900 pairs. Z counts those without a completion.

       type   f   g   N₄   N   D   Z   W

       1 2 7   1   3   5184   32767   350–455   0   119782180

       1 3 3 3   1   1   5184   32769   350–455   0   119801340

       1 3 6   1   1   5184   32769   350–455   0   119801340

       1 4 5   1   1   5184   32769   350–455   0   119801340

       1 9   1   1   5184   32769   350–455   0   119801340

       2 2 2 2 2   0   10   5200   33040   356–456   0   121772800

       2 2 2 4   0   6   5200   33044   356–456   0   121811160

       2 2 3 3   0   4   5200   33046   356–456   0   121830340

    Σ N = 262973 ,      Σ W = 964401840 ,      Σ (W−10N) = 961772110 .

For the last partition, 2 2 3 3, start from the constant term at the given width and subtract the two fixed-point contributions.

    33050 − 0 − 4 = 33046 .

This type gives 720 prefixes of length three and 5200 of length four. Its extension counts take 7 distinct values and sum to 330460, counting each candidate ten times.

## Table 20   Transversals at width 10

### Partitions 34 through 42 of 42

Each row describes a decomposition of 50 rim points. There are 1000 cross-group pairs and 100 forbidden matches. The range of D uses the other 900 pairs. Z counts those without a completion.

       type   f   g   N₄   N   D   Z   W

       2 2 6   0   4   5200   33046   356–456   0   121830340

       2 3 5   0   2   5200   33048   356–456   0   121849520

       2 4 4   0   2   5200   33048   356–456   0   121849520

       2 8   0   2   5200   33048   356–456   0   121849520

       3 3 4   0   0   5200   33050   356–456   0   121868700

       3 7   0   0   5200   33050   356–456   0   121868700

       4 6   0   0   5200   33050   356–456   0   121868700

       5 5   0   0   5200   33050   356–456   0   121868700

       10   0   0   5200   33050   356–456   0   121868700

    Σ N = 297440 ,      Σ W = 1096722400 ,      Σ (W−10N) = 1093748000 .

For the last partition, 10, start from the constant term at the given width and subtract the two fixed-point contributions.

    33050 − 0 − 0 = 33050 .

This type gives 720 prefixes of length three and 5200 of length four. Its extension counts take 6 distinct values and sum to 330500, counting each candidate ten times.

## Table 21   Transversals at width 11

### Partitions 1 through 9 of 56

Each row describes a decomposition of 55 rim points. There are 1210 cross-group pairs and 110 forbidden matches. The range of D uses the other 1100 pairs. Z counts those without a completion.

       type   f   g   N₄   N   D   Z   W

       1 1 1 1 1 1 1 1 1 1 1   11   11   7920   55440   504–504   0   279417600

       1 1 1 1 1 1 1 1 1 2   9   11   7956   56160   504–648   0   286993440

       1 1 1 1 1 1 1 1 3   8   8   7974   56523   504–649   0   290842230

       1 1 1 1 1 1 1 2 2   7   11   7992   56880   504–650   0   294617040

       1 1 1 1 1 1 1 4   7   7   7992   56884   504–650   0   294674360

       1 1 1 1 1 1 2 3   6   8   8010   57243   504–651   0   298489770

       1 1 1 1 1 1 5   6   6   8010   57245   504–651   0   298518450

       1 1 1 1 1 2 2 2   5   11   8028   57600   504–652   0   302288400

       1 1 1 1 1 2 4   5   7   8028   57604   504–652   0   302345800

    Σ N = 511579 ,      Σ W = 2648187090 ,      Σ (W−10N) = 2643071300 .

For the last partition, 1 1 1 1 1 2 4, start from the constant term at the given width and subtract the two fixed-point contributions.

    59411 − 1800 − 7 = 57604 .

This type gives 990 prefixes of length three and 8028 of length four. Its extension counts take 11 distinct values and sum to 576040, counting each candidate ten times.

## Table 22   Transversals at width 11

### Partitions 10 through 18 of 56

Each row describes a decomposition of 55 rim points. There are 1210 cross-group pairs and 110 forbidden matches. The range of D uses the other 1100 pairs. Z counts those without a completion.

       type   f   g   N₄   N   D   Z   W

       1 1 1 1 1 3 3   5   5   8028   57606   504–652   0   302374500

       1 1 1 1 1 6   5   5   8028   57606   504–652   0   302374500

       1 1 1 1 2 2 3   4   8   8046   57963   504–653   0   306185070

       1 1 1 1 2 5   4   6   8046   57965   504–653   0   306213790

       1 1 1 1 3 4   4   4   8046   57967   504–653   0   306242510

       1 1 1 1 7   4   4   8046   57967   504–653   0   306242510

       1 1 1 2 2 2 2   3   11   8064   58320   504–654   0   310007520

       1 1 1 2 2 4   3   7   8064   58324   504–654   0   310065000

       1 1 1 2 3 3   3   5   8064   58326   504–654   0   310093740

    Σ N = 522044 ,      Σ W = 2759799140 ,      Σ (W−10N) = 2754578700 .

For the last partition, 1 1 1 2 3 3, start from the constant term at the given width and subtract the two fixed-point contributions.

    59411 − 1080 − 5 = 58326 .

This type gives 990 prefixes of length three and 8064 of length four. Its extension counts take 11 distinct values and sum to 583260, counting each candidate ten times.

## Table 23   Transversals at width 11

### Partitions 19 through 28 of 56

Each row describes a decomposition of 55 rim points. There are 1210 cross-group pairs and 110 forbidden matches. The range of D uses the other 1100 pairs. Z counts those without a completion.

       type   f   g   N₄   N   D   Z   W

       1 1 1 2 6   3   5   8064   58326   504–654   0   310093740

       1 1 1 3 5   3   3   8064   58328   504–654   0   310122480

       1 1 1 4 4   3   3   8064   58328   504–654   0   310122480

       1 1 1 8   3   3   8064   58328   504–654   0   310122480

       1 1 2 2 2 3   2   8   8082   58683   504–655   0   313928130

       1 1 2 2 5   2   6   8082   58685   504–655   0   313956890

       1 1 2 3 4   2   4   8082   58687   504–655   0   313985650

       1 1 2 7   2   4   8082   58687   504–655   0   313985650

       1 1 3 3 3   2   2   8082   58689   504–655   0   314014410

       1 1 3 6   2   2   8082   58689   504–655   0   314014410

    Σ N = 585430 ,      Σ W = 3124346320 ,      Σ (W−10N) = 3118492020 .

For the last partition, 1 1 3 6, start from the constant term at the given width and subtract the two fixed-point contributions.

    59411 − 720 − 2 = 58689 .

This type gives 990 prefixes of length three and 8082 of length four. Its extension counts take 10 distinct values and sum to 586890, counting each candidate ten times.

## Table 24   Transversals at width 11

### Partitions 29 through 37 of 56

Each row describes a decomposition of 55 rim points. There are 1210 cross-group pairs and 110 forbidden matches. The range of D uses the other 1100 pairs. Z counts those without a completion.

       type   f   g   N₄   N   D   Z   W

       1 1 4 5   2   2   8082   58689   504–655   0   314014410

       1 1 9   2   2   8082   58689   504–655   0   314014410

       1 2 2 2 2 2   1   11   8100   59040   520–656   0   317774400

       1 2 2 2 4   1   7   8100   59044   520–656   0   317831960

       1 2 2 3 3   1   5   8100   59046   520–656   0   317860740

       1 2 2 6   1   5   8100   59046   520–656   0   317860740

       1 2 3 5   1   3   8100   59048   520–656   0   317889520

       1 2 4 4   1   3   8100   59048   520–656   0   317889520

       1 2 8   1   3   8100   59048   520–656   0   317889520

    Σ N = 530698 ,      Σ W = 2853025220 ,      Σ (W−10N) = 2847718240 .

For the last partition, 1 2 8, start from the constant term at the given width and subtract the two fixed-point contributions.

    59411 − 360 − 3 = 59048 .

This type gives 990 prefixes of length three and 8100 of length four. Its extension counts take 8 distinct values and sum to 590480, counting each candidate ten times.

## Table 25   Transversals at width 11

### Partitions 38 through 46 of 56

Each row describes a decomposition of 55 rim points. There are 1210 cross-group pairs and 110 forbidden matches. The range of D uses the other 1100 pairs. Z counts those without a completion.

       type   f   g   N₄   N   D   Z   W

       1 3 3 4   1   1   8100   59050   520–656   0   317918300

       1 3 7   1   1   8100   59050   520–656   0   317918300

       1 4 6   1   1   8100   59050   520–656   0   317918300

       1 5 5   1   1   8100   59050   520–656   0   317918300

       1 10   1   1   8100   59050   520–656   0   317918300

       2 2 2 2 3   0   8   8118   59403   527–657   0   321718950

       2 2 2 5   0   6   8118   59405   527–657   0   321747750

       2 2 3 4   0   4   8118   59407   527–657   0   321776550

       2 2 7   0   4   8118   59407   527–657   0   321776550

    Σ N = 532872 ,      Σ W = 2876611300 ,      Σ (W−10N) = 2871282580 .

For the last partition, 2 2 7, start from the constant term at the given width and subtract the two fixed-point contributions.

    59411 − 0 − 4 = 59407 .

This type gives 990 prefixes of length three and 8118 of length four. Its extension counts take 7 distinct values and sum to 594070, counting each candidate ten times.

## Table 26   Transversals at width 11

### Partitions 47 through 56 of 56

Each row describes a decomposition of 55 rim points. There are 1210 cross-group pairs and 110 forbidden matches. The range of D uses the other 1100 pairs. Z counts those without a completion.

       type   f   g   N₄   N   D   Z   W

       2 3 3 3   0   2   8118   59409   527–657   0   321805350

       2 3 6   0   2   8118   59409   527–657   0   321805350

       2 4 5   0   2   8118   59409   527–657   0   321805350

       2 9   0   2   8118   59409   527–657   0   321805350

       3 3 5   0   0   8118   59411   527–657   0   321834150

       3 4 4   0   0   8118   59411   527–657   0   321834150

       3 8   0   0   8118   59411   527–657   0   321834150

       4 7   0   0   8118   59411   527–657   0   321834150

       5 6   0   0   8118   59411   527–657   0   321834150

       11   0   0   8118   59411   527–657   0   321834150

    Σ N = 594102 ,      Σ W = 3218226300 ,      Σ (W−10N) = 3212285280 .

For the last partition, 11, start from the constant term at the given width and subtract the two fixed-point contributions.

    59411 − 0 − 0 = 59411 .

This type gives 990 prefixes of length three and 8118 of length four. Its extension counts take 6 distinct values and sum to 594110, counting each candidate ten times.
