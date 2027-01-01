# Incidence trees and rectangles with 42 or more partners

*Study 890   ·   Partial lines and counts by rectangle type*

Zijia Zhang  ·  2027-01-02  ·  Working paper, not peer reviewed

Research, writing and formalization assisted by ChatGPT.

Assume a degree-57 Moore graph of diameter two with no Petersen subgraph. For the six classes of based closed rectangles in Study 887, we lower the partner ceiling from 874 to 873.

Suppose also that exactly three exterior positions per pentagon lie outside transpositions and all claw periods are at most six. Let Z(j) count rectangles with at least j partners. Then

```
Z(41) ≥ 203,844       Z(42) ≥ 79,803
```

The earlier floor for Z(41) was 22,575. The main gain comes from weighting the six types separately. For the local ceiling, four known sites force a fifth to use three exterior rows.

These necessary conditions still leave the zero-copy case open. Section 24 specifies the computer-assisted proof boundary.

# 02   A base and two readings

Fix an unoriented edge xy. The other 56 neighbours of x label rows and those of y label columns. Write (r,c) for the unique common neighbour of row and column vertices. The absence of triangles and squares makes these cells distinct and exhausts the vertices.

```
2 + 112 + 56² = 3,250
```

Each cell has 55 grid neighbours, one in each other row and column since a repetition gives a short cycle. Every pair of rows or columns therefore carries a perfect matching. Read at O=(0,0) in two ways.

```
E(i,j)    (0,0) ∼ (i,j)
B(i,j)    (i,0) ∼ (0,j)
```

Both are bijections between the remaining labels. A pair in both readings would give a Petersen graph on the four cells, their four labels and x,y. This also forbids transpositions in a row matching.

# 03   Closed rectangles and singleton partners

Choose cyclic orders on rows and columns. Each crossing is adjacent to its simultaneous successor. Reverse both orders together without changing the rectangle. Allow the following sizes and their transposes.

```
3×5    4×5    4×6    5×5    5×6    6×6
```

The row matching of an oriented grid edge determines the column cycle and the column matching determines the row cycle. Distinct intersecting rectangles cannot share an edge or even an undirected step on one axis. Starting at a common cell that step would repeat a grid edge.

Partners share a base and a cell and differ in both support sets. Study 887 §5 uses the pentagon exterior permutation to bound the rectangles at a cell by 26. Area at most 30 gives at most 750 partners.

Indeed, step by twos around x,r,(r,c),c,y and match exterior neighbours. The two neighbouring rows of each rectangle form a transposition. A fixed point would close a second pentagon in star order, giving Petersen. At least three of the 55 positions lie outside transpositions.

Fix a six by six F, numbered cyclically modulo six. A partner sharing just one cell takes two exterior rows and two exterior columns there.

# 04   Full cells and arrows

Outside the two steps of F the internal offsets are 2,3,4. Reading E cannot match all three rows internally. Equal offsets give short cycles along F. Both remaining permutations (3,4,2) and (4,2,3) make two neighbours of O adjacent. Thus the singleton count s is at most 24.

Call s=24 full. At most one further partner G can occur there. If present it has an internal neighbouring step, or the 50 exterior labels on each axis would all be taken.

If only row steps are internal, call the record vertical. Draw arrows to the corresponding shared cells in the same column. A recorded target has the same G by uniqueness and must point back. Transpose for horizontal records.

G switches the pairing of its neighbouring labels between E and B. It takes one or two internal rows. Both readings have n=2 or 1 remaining internal edges on the same rows since exterior columns are exhausted.

# 05   Records and mixed corners

The two column sets must differ. Otherwise the sole internal row for n=1 or the sole free exterior row for n=2 repeats its column in both readings. Test coordinates, matching, triangles, squares and opposite diagonals against 36 synchronous edges. This leaves 108 extra edges and 432 conflicting pairs.

Choose n compatible edges per reading. There are eight possibilities for each n and orientation, 32 in total. Each specifies all extra internal edges of both readings. Test required versus excluded edges across records, then short cycles in the union.

If both axes have internal steps, call the cell mixed. The two steps span four shared corners with a G diagonal. For exactly one internal step per axis, the reading containing that diagonal also uses an exterior pair, so at least one of two residual rows matches internally. In the other reading both do.

Index from zero, first one arrow then two, vertical before horizontal in each group. Sort each octet lexicographically by missing row offset, E list and B list. Set the first key to zero for two arrows.

# 06   Conservation on a partial line

Fix an internal row r. For each exterior row u draw c→t in colour u if (r,c) meets (u,t) and both columns belong to F. Remove edges used by F and all its partners.

Occupation in the forward reading at c is equivalent to occupation of this edge in reverse at t. Every arc has a unique colour, each colour has in- and out-degree at most one, and loops and monochromatic digons are forbidden.

A vertical record exhausts exterior columns. Each free exterior row gives one incoming and one outgoing arc. Their offsets are those among 2,3,4 unused by internal edges in the two readings. A horizontal record exhausts exterior rows and admits no arc.

With five recorded cells, total in-out equality forces balance at the sixth for each colour. No loops means all arcs are known. They must split into simple directed cycles of length three to six, possibly sharing vertices.

Encode i→j by bit 6i+j. Enumerate all 28 simple directed cycles using steps 2,3,4. Pick an uncovered arc, try every contained cycle using it and recursively remove that cycle.

# 07   Four sites force three colours

Suppose columns 0,2,4,5 have vertical records with outgoing offsets 3,4 and incoming offsets 2,3. Write f(i,j) for the colour of i→j. At each recorded site the two incoming colours equal the outgoing pair. A colour cannot immediately reverse.

```
f(4,1) = f(0,4) = f(3,0)
f(1,5) = f(5,2) = f(2,0) = f(0,3)
```

The opposite arcs between 0 and 3 separate these colours. The colour f(1,4) differs from both by reversal and by the outgoing pair at 1. Column 1 requires three colours. A full cell has at most 50−48=2 available exterior rows.

For a separate check, take just the eleven arcs fixed by these four sites. Ten nonempty colour classes balance at all four. Up to colour names there is only one partition.

# 08   A component gains at most one

Put the 36 cells of F on one side and all its nonsingleton partners on the other. Join by incidence. Keep isolated cells. Write a=24−s at each site. In a connected component let n count sites, h partners, i incidence edges and A total deficiency.

```
n + h − 1 ≤ i ≤ n + A        h − A ≤ 1
```

Connectivity gives the left bound and 25 partners per cell the right. Gain one means exactly a tree filling all 1+a nonsingleton places at each site. Call this a saturated tree. Each has at least two sites. Its leaves are precisely the full sites, since all partner degrees are at least two.

```
d(F) = 864 + Σ (h − A)
```

If d(F) is at least 874, choose any ten saturated trees. No saturation is assumed elsewhere. Track these ten only, still deleting the edges of all partners in the matching argument.

# 09   Leaves and the small-tree threshold

In a saturated tree let q be the degree of a partner, its intersection area. Write b for the sum of degrees minus two over nonleaf sites. The two degree sums give

```
Σ(q−1) = n−1        leaves = 2 + Σ(q−2) + b
```

A two-site tree is one double with reciprocal single arrows. A three-site tree consists of two doubles pointing to a common centre or one triple. In the latter case the three sites are collinear. Internal steps have no isolated vertex and form a path or triangle.

Among the ten trees let k,t count those of sizes two and three, with m others. The remaining count includes sites outside the selection.

```
m = 10−k−t       w = 2k+t−4
36−2k−3t = 4m+w ≥ 4m
```

First require 2k+t≥4 and at least m−w four-site trees. If we then choose a trees of size four and b of size five with d of size at least six left, we need b+2d≤w.

# 10   Covering the small selections

Number a site by 6r+c. Test reciprocity, edge conflicts and arc restrictions across orientations. Two records joined by an arrow in a small tree occupy at most three sites including targets. This gives 720 double placements and 5,304 three-site placements.

```
2,520 + 2,592 + 192 = 5,304
```

The terms are common centres, paths and triangles. If k>0, put a double in one column. Exchange ends and translate to start at 0 with row difference 2 or 3. There are 18 roots.

When k=0 and a nontriangle occurs, root there. Move a recorded cell to 0 and transpose its arrows to vertical if necessary. Minimize lexicographically over the choices, giving 74 roots. Normalize triangle-only sets similarly.

Recursively add disjoint compatible trees. Keep every selection reaching the threshold with k+t≤10, including extendible ones.

# 11   Normalization and four-site trees

There are 37,132 rooted selections. Tests on the union of required edges for short cycles, matching and opposite diagonals leave 27,262. Section 6 on rows and columns leaves 25,818.

Further tests use only k, occupied sites and records, marking unrecorded centres separately. Independent translations, simultaneous reversal and transposition preserve the tests. Taking representatives leaves 4,464 cases. Occupancy and k determine t.

For four sites use Σ(q−1)=3. One partner of size four occupies a Cartesian product. For a mixed two by two, translate one diagonal endpoint to 0 and merge the four full-corner tests of §5.

```
other endpoint    15   16   20   22   26   27
joint choices      0    1    0    0    1    0
valid unions       0    0    0    0    0    0
```

Thus the single four-site partner needs only one-axis records. Other trees are a triple joined to a double or three doubles forming a star or path. The two inner sites of a path must share a row or column.

Both surviving joint choices require the triangle on sites 0,16,26. This explains the union check.

# 12   Nine shapes on five sites

Assign records to leaves of four-site candidates, keeping arrows within the partner. A first test for m−w compatible candidates leaves 552 cases. Filter candidates again by edge unions and lines. Generate five-site trees by partitions of q−1.

```
4      3+1      2+2      2+1+1      1+1+1+1
1       1        1         3            3
```

A single five-site partner lies on a line. For a quadruple with a double, if the quadruple has a mixed corner, allow any available diagonal spanning the four corners and leave its three leaf records unspecified. Two triples meet at a centre.

With a triple and two doubles, all meet at one centre or two nonleaves are joined by the triple or by a double. Four doubles give the ordinary five-vertex star, fork and path.

Each internal double joins sites on a line. Drop the three-site bound on adjacent records for these larger trees. Relaxations only add candidates.

# 13   When to retain a prefix

Order the four-site candidates before the five-site ones. Keep sites disjoint and records compatible, checking the union of required edges and §6 after each choice. With d trees still needed, decrease the remaining w by one for each five-site choice.

Once 2d is at most the remaining allowance, send the prefix for testing with every other tree of size at least six. Continue exploring longer choices as well. If j candidates remain and 2j is less than 2d minus the allowance, completion is impossible.

```
sites left       trees needed       prefixes
    12                2                153
    13                2                  2
    18                3                  1
```

No prefix has d=0 or 1. Write U for the remaining cells. Retain one-axis records I compatible with the prefix and pointing into U, and unexcluded diagonals J with all four corners in U.

Additional records must respect all existing forbidden edges. A candidate record triggers fresh line tests on the enlarged prefix. For a candidate diagonal, retest its union with the known edges.

# 14   Necessary subsets of a large tree

Each remaining tree has at most the size of U minus 6(d−1) sites, hence at most six or seven. It must contain at least one of the following subsets.

If all partners are doubles, take two distinct leaf records with single arrows and include their sources and targets. If some partner has q≥3, there are at least three leaves. When all leaves have one-axis records take three distinct leaves with all their targets.

Otherwise a leaf is mixed. Take the four corners of one of its diagonals in J. Permit even mutually incompatible local choices during generation. Drop oversize sets and proper supersets of other candidates. Each real tree still contains a retained set.

```
sets      0     1     3     3     5     9
pair     no    no    no   yes   yes   yes
cases    73    39    23    10    10     1
```

Each prefix needs two disjoint subsets. All 21 survivors require two six-site trees on exactly twelve sites.

# 15   The two terminal partners

In the 21 cases I has neither single arrows nor a record with two arrows of offsets 2,4. The latter records are precisely indices 19,20 and their transposes 27,28, numbered from zero.

If a six-site tree has several partners, deleting its leaf cells leaves a tree without changing any remaining cell degree. At least two terminal partners each have just one nonleaf cell. A terminal double needs a single arrow, so each has q≥3.

```
Σ(q−1) = 5
```

One terminal must be a triple. Its two full leaves each have two arrows. Thus all three collinear labels are mutually adjacent in the partner order. No F step can be reused. Three independent labels on the six-cycle must alternate, forcing the forbidden offsets 2,4.

Each tree thus has a single partner and all six sites are full. Both axis sets must differ from those of F, so the intersection is two by three or its transpose.

# 16   Diagonals in a six-site intersection

Call the shared labels on the shorter axis the pair. If they are nonconsecutive in the partner order, every full site needs two internal steps along the triple axis. Alternation as in §15 is again impossible.

The pair therefore gives a step. An isolated label on the other axis would give a single arrow at its sites. Thus the three labels have two or three steps. Each gives one diagonal with the step of the pair. The corner sets together cover all six sites.

Try each Cartesian six-subset of U. Choose two or three edges of J and test coverage and the union with required edges. At any site covered by just one corner set, exactly one step on each axis is internal. Repeat the corner test of §5 there.

Corner witnesses can be chosen independently, still a necessary test. Twenty prefixes lack two disjoint supports. In the last one each support has a unique diagonal choice.

# 17   The last pair of supports

The remaining columns 1,3 combine with the even and odd rows to form the two supports. In site numbers the diagonals are

```
A    (1,27)    (3,13)    (15,25)
B    (7,33)    (9,19)    (21,31)
```

The other four columns carry record 19 on even rows and 20 on odd rows. Record 19 uses (3,2) in E and (3,4) in B. Row zero has the four sites of §7, forcing column 1 to be nonfull, contrary to §15.

Ten saturated trees are impossible. By §8 and the bound for smaller rectangles, every rectangle has at most 873 partners.

As a check, add a virtual arc 3→1. Partner occupation excludes free arcs between the gaps. With only two colours available, two exits and one entrance at 1 leave a unique surplus colour, deficient at 3. Closing it should yield a cycle partition, also ruled out computationally.

# 18   From one rectangle to a population

Count over all bases. Let C be the number of based cells and A the total rectangle area. Type i has area aᵢ and weight dᵢ=3 for three by five and 2 otherwise. Let D be total area weighted by dᵢ. The notation d(F) still counts partners.

```
C = 92,625 × 56² = 290,472,000
D = Σ dᵢ aᵢ       Z(j) = # { F with d(F) ≥ j }
```

Under the two additional hypotheses of §1, Study 887 gives D≥28C and area-weighted degree sum H≥161A/4. Substitution of 873 alone gives

```
4 × 36 × (873−40) Z(41) ≥ A ≥ 28C/3
Z(41) ≥ 22,602
```

To use differences in area and overlap, give each partner of a type i rectangle value Tᵢ. We prove two inequalities of the form below. M bounds the excess supplied by any one rectangle.

```
λ D ≤ (28λ−z) C + M Z(b+1)
```

# 19   Two integer certificates

The cut b is the partner count to exceed. At a common cell each side contributes w to a meeting. Each side contributes T per partner. On an axis of length n, charge p(n) for internal neighbours and q(n) for equal axis sets.

```
type       35     45     46     55     56     66
w 40      168    100    157     81    115    157
T 40      336    472   1026    324    774   1413
w 41     6360   3708   6152   3031   4355   6152
T 41    12720  17256  40092  12126  29310  55368
```

The axis charges and aggregate parameters follow. Unlisted q values vanish.

```
b      p(3)    p(4)    p(5)    p(6)    q(6)
40       0       66      84      49      59
41       0     2574    3180    1855    2442
b        λ       z       28λ−z           M
40    1050     826       28574     1177029
41   40440   12656     1119664    46066176
```

Linear programming suggested the coefficients and integer constraints selected them. Only the checks in the next two sections matter for the proof. Neither solver accuracy nor optimality is required.

# 20   Checking a meeting

Let dimensions be (a,c) and (u,v) with intersection h by k. On s common labels a cycle of length n has at least e(n,s) internal edges, since each omitted label cuts at most two. The cycles share no step by §3.

```
e(n,s) = max(0,2s−n)
1 ≤ s ≤ min(n,m)      2(e(n,s)+e(m,s)) ≤ s(s−1)
```

At each common cell charge the first rectangle p(n) for each neighbouring label of the second inside the first support. Add q(n) for equal sets. Sum in both directions. Each internal step pays at both ends, so actual charges are at least J.

```
f(n,m,s) = 2p(n)e(m,s) + 2p(m)e(n,s)
           + 2s q(n) [n=m=s]
J = k f(a,u,h) + h f(c,v,k)
(wᵢ+wⱼ) hk ≤ J + (Tᵢ+Tⱼ) [partners]
```

Check the last line with the first orientation fixed, both orientations of the second and h,k from 1 to 6. Of 2,592 records, 1,259 pass the axis tests. The two tables have 44 and 38 equalities.

# 21   The cell budget and summation

Neighbour labels of a meeting cannot be reused by another rectangle at that cell. On each axis only n−3 internal labels remain. For n≤6 at most one other rectangle can have the same axis set since each needs two labels. Hence type i pays at most Bᵢ per cell.

```
g(n) = (n−3)p(n)+q(n)      Bᵢ = g(a)+g(c)
```

Check 6×27 entries per table, with m the multiplicity of the cell. Lean uses the common multiple 1800 to clear denominators.

```
m (λdᵢ + Bᵢ + b Tᵢ/aᵢ) ≤ m(m−1) wᵢ + 28λ−z
```

For positive m sum over the m rectangles at the cell and divide by m. For an empty cell keep only the right constant. Sum over all cells. The meeting terms on the right are exactly the left sides in §20 summed over unordered meetings. The Bᵢ terms cover all J charges.

```
λ D + b Σ Tᵢ ≤ (28λ−z) C + Σ Tᵢ d(F)
```

Both sums now run over rectangles. Each partner pays its own T, so no further factor of two occurs.

# 22   Population bounds

Use limits Uᵢ equal to 25 times area for the first five types and the bound of §17 for the last. Maximize Tᵢ(Uᵢ−b) over types at each cut.

```
U       375    500    600    625    750    873
M(40) = 1413 × 833 = 1,177,029
M(41) = 55368 × 832 = 46,066,176
```

Terms at or below the cut contribute at most zero. Each remaining term contributes at most M. This proves the last inequality of §18. For D≥28C we obtain M Z(b+1)≥zC, hence

```
1,177,029 Z(41) ≥ 239,929,872,000
46,066,176 Z(42) ≥ 3,676,213,632,000
Z(41) ≥ 203,844      Z(42) ≥ 79,803
```

The second set is contained in the first. The counts cannot be added. Rectangles retain their base and may share partners. Neither count enumerates Petersen copies.

# 23   Allowing long periods

Match children successively around the three branches of a claw. A k-cycle of the resulting permutation contributes 3k positions. R counts positions of period at least seven. L is five times the total number of positions outside transpositions in the pentagon exterior permutations.

Use the nonnegative correction E of Study 887 §§19–20. Setting it to zero is also valid and gives a weaker input.

```
K = 16R + 54(L−871,416,000) − E
168C ≤ 6D + K
6M Z(b+1) ≥ 6zC − λ K
```

Thus K≤1,371,027,839 forces positive Z(41) and K≤545,432,289 forces positive Z(42). At the minimum pentagon count of long positions, R≤34,089,518 suffices for the second conclusion.

We have not derived these K bounds from Petersen exclusion or proved that 42 partners force a contradiction. Nine four-site trees fit the site budget without smaller trees. Further improvement needs to handle that case.

# 24   Proof boundary and reproduction

Lean 4.19.0 checks 34 theorems. Test.threeColours deduces three distinct colours from the matching equations. Count treats incidence arithmetic, tree counts and sizes. Test checks exclusions of cycle partitions and the masks for 156 suffixes.

Count.ceiling requires Book and Profile. Profile supplies the reduction from a ten-tree selection to the finite tests. The graph interpretation, enumeration coverage and corner classification rely on text and Python. Formalization from the Moore axioms remains incomplete.

Price checks the integer certificates. Ledger derives the aggregate inequality from counting identities, charge capacity and degree limits in Data. It then derives population or existence results given D or K. The global input comes from Study 887.

Run replay.sh in the archive. The audit.py program rebuilds tables. The check.py program independently enumerates rooted selections and arcs, rechecks coefficients and audits axioms. See the accompanying README for the proof map and versions.
