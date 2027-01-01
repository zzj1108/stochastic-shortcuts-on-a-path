# Matching across centres and extending blocks

*Study 885   ·   Rectangles, open paths and block crossings*

Zijia Zhang  ·  2027-01-01  ·  Working paper, not peer reviewed

Research, writing and formalization assisted by ChatGPT.

Suppose a Moore graph of degree 57 and diameter two exists and contains no Petersen copy. If every pentagon permutation has one three-cycle and 26 transpositions, the matchings at adjacent centres must satisfy

```
R + 24G ≥ 968,240,000
```

R counts claw positions of period at least seven. G counts rectangles on which both endpoint matchings close, of the sizes in Section 11. With no such long periods the graph needs at least 40,343,334 rectangles.

A second result allows any Petersen count. In any completion of the partial graph of Study 884, at least 62,566 of the 71,064 missing edges between the original 54 active branches must cross blocks.

The new constraints still leave the zero-copy case open.

# 02   Host and counting conventions

The host is simple on 3,250 vertices, regular of degree 57, with no triangles or quadrangles and one common neighbour per nonadjacent distinct pair. P counts Petersen copies by vertex set. Sections 3–16 assume P = 0.

Add common neighbours of the three opposite pairs to each unoriented hexagon. This gives a nine-point state with a hexagonal core and three tips. Remove the ten deletions per Petersen copy to leave N open states. H counts pentagons.

```
N = 2,662,660,000 − 10P          H = 58,094,400
```

Each core vertex with its three neighbours in the state gives a claw. The three neighbours are branches at this centre, with 56 children each. Host adjacency perfectly matches different sets of children.

# 03   The two local periods

A k-cycle of the lap through three branches gives a face of period k, independent of orientation and start. Five consecutive children together with the claw form a window. Each face gives 3k positions and each state gives six claw positions.

For each core edge take the three-edge arc centred there and the tip joining its ends. This gives a pentagon. Match its 55 outside labels in star order. Call the edge long if its state lies on a pentagon orbit of period at least three. Sum these occurrences as L.

Give half of each long occurrence to each endpoint. Group by claw period as below, using Study 872, Sections 8–10 and Study 883, Sections 3–6.

```
k             3       4       5,6       ≥7
6N            M       W        U         R
L             L₃      L₄       L₅₆       L₇
V = U + R             M + W + V = 6N
```

# 04   Reading a base edge in both directions

Fix a host edge xy, taking neighbours of x other than y as rows, and neighbours of y other than x as columns. Cell p(r,i) is the common neighbour of row r and column i. Row pairs give permutations of the columns and column pairs give permutations of the rows.

```
p(r,i) ∼ p(s,j)     ⇔     πᵣₛ(i) = j     ⇔     σᵢⱼ(r) = s
```

The two periods of this grid edge are those of the claw at x with branches y, r, s and the claw at y with branches x, i, j. It represents two states, using p(r,j) and p(s,i) in turn as a tip.

Count an unoriented grid edge once per base endpoint. From x the column permutation gives the local period and the row permutation gives the opposite period. See Study 882, Section 5.

# 05   Paths and cycles from a column order

Fix local period k equal to five or six. Choose one orientation w for each inverse pair of supported orders on the columns. Draw an arrow between two rows when the matching advances by w on those columns. Each row-pair cycle is recorded exactly once.

Fix a column step from i to j in w. All arrows are arcs of the same row permutation σᵢⱼ. Every row thus has at most one incoming and one outgoing arrow. Ignoring isolates leaves directed paths and directed cycles.

An arrow represents k grid edges. A cycle of a arrows gives a rectangle on a rows and k columns, with edges advancing simultaneously in both orders. This is what we mean by a closed rectangle.

```
p(rₜ,iⱼ) ∼ p(rₜ₊₁,iⱼ₊₁)          t mod a,  j mod k
```

# 06   Why path count equals unpaired sides

Read each face once for each of its three branches. At the base toward y, the start of the arrow from r to s corresponds to the side yr, and its end to the side ys.

An incoming arrow from t to r uses the same column order with opposite traversal on yr. This is exactly a full reverse pair in Study 884. Conversely a full mate supplies that incoming arrow under the chosen orientation. The terminal end works the same way.

Each unpaired side gives one path endpoint at each of its two branch readings. Each path has two ends. Globally the number u of paths equals the total number of unpaired sides of periods five and six.

The circular word of reversing branches changes at least twice when nonconstant. Each change contributes one unit to the long-edge shares by Study 883, Sections 6 and 14.

```
2u ≤ L₅₆
```

# 07   A Petersen obstruction on three rows

Take three successive rows on six cyclic columns. The first two row steps hold on every column. If the return to the first row is present at two opposite column steps, the six cells below form a hexagon.

Opposite cells share a row. Adding the three row vertices and x gives Petersen. This excludes three by six rectangles. On a path of length two at most three of the six opposite periods can be three.

Dashed edges are the two returns. The rows repeat in order zero, one, two.

# 08   When a path must close

Let a path visit a+1 distinct rows with order w on the columns. For each column step j of w, take the cycle of the row permutation containing this path and denote its length by ℓⱼ. The same a consecutive arrows occur in all of them.

```
a + 1 ≤ ℓⱼ ≤ 56
```

If every length equals a+1, all column steps send the final row back to the first and the path closes. At least one length is therefore at least a+2. In particular a is at most 54.

This conclusion concerns the whole order. For example, with a equal to three some steps may close on four rows while others extend outside. This distinction matters for the five returns of the next section.

# 09   Five returns require a longer orbit

Take a = 3 and k = 6 with five opposite periods equal to four. Put the missing step last. The matching from the final row back to the first follows w for five steps. The sixth cannot close, since this would close the whole path.

The five steps visit six distinct labels. Their cycle in this matching has length at least seven. The five returning grid edges each give one position of local period at least seven and opposite period four.

Given such a return, read its four-cycle in the chosen direction. Removing the return recovers the three other arrows. The first row pair and the specified column arc determine their matching cycle uniquely, recovering w and the entire path. Reversing the reading gives the same object.

Distinct paths cannot claim the same return. Assign an extra charge of five to each such path, paid by those five positions.

# 10   The weight of a path

Weight a local position of period at least five by three, two or one according as its opposite period is three, four or at least five. For each column step the opposite period stays constant along the path. Write b for positions on the path opposite periods at least seven and e for the extra charge of Section 9.

```
C = a Σⱼ max(1, 6 − ℓⱼ)          C ≤ 30 + b + e
```

For lengths one through five the largest allowed values after subtracting b and e are tabulated using Sections 7–9. At length six or more all opposite periods are at least seven and C = b.

```
a              1      2      3      4      5
k = 5         15     28     27     20     20
k = 6         18     30     30     24     25
```

For k six and a three, at most four periods of four give at most 3 × (8 + 2) = 30. With five, the weight is at most 33 and Section 9 pays the excess.

# 11   Rectangles and multiplicity

Count a rectangle by its base and actual set of matching edges, forgetting start and orientation. The base and one grid edge determine both cycles. Reading a rectangle from the other end therefore gives the same edge set.

Let G count the six types below. Each endpoint of period five or six contributes one reading. When both endpoints qualify, count the positions twice. D is the total weight and S the corresponding number of positions.

```
            3×5    4×5    4×6    5×5    5×6    6×6
D            45     40     48     50     60     72
S            15     20     24     50     60     72
S ≤ D ≤ 72G
```

A four by six has 24 positions on the period-six side, each of weight two. Cycles with an opposite period of at least seven are accounted for separately. Section 7 excludes three by six.

# 12   A required weight from core edges

Count core edges with states. Let A₃₃, 2B and 2b denote the counts joining two threes, two fours and a three with a four. A₃ᵥ and A₄ᵥ join three or four to at least five. Under the no-copy hypothesis Study 883, Sections 11–12 gives

```
A₃₃ ≤ L₃         B ≤ L₄         3b ≤ M + 6L₄
2M = 2A₃₃ + 2b + A₃ᵥ
2W = 4B + 2b + A₄ᵥ
```

Each grid edge has two states. The count with local period at least five and opposite period three is half A₃ᵥ, and likewise for four. The total weight of Section 10 is K.

```
K = V + A₃ᵥ + A₄ᵥ/2
```

The first identity and the estimate on b give 2b ≤ A₃₃ + A₃ᵥ/2 + 6L₄. Adding M and W back to V gives

```
6N ≤ 2L₃ + 8L₄ + K
```

# 13   Combining charges across a base

Split the R positions of period at least seven into h₃, h₄ and hᵥ by opposite period, with the last class opposite at least five. Their weight is exactly 3h₃ + 2h₄ + hᵥ.

The total extra charge of Section 9 is at most h₄. The sum of the path counts b plus positions in closed readings of period five or six opposite at least seven is at most hᵥ. Switching endpoints on the very same grid edge gives distinct corresponding positions.

```
K ≤ 30u + D + h₄ + hᵥ + 3h₃ + 2h₄ + hᵥ
K ≤ 15L₅₆ + D + 3R − hᵥ
```

Substituting into the preceding section gives the following necessary inequality throughout the no-copy case.

```
6N + hᵥ ≤ 2L₃ + 8L₄ + 15L₅₆ + D + 3R
```

# 14   How many rectangles are required?

When P vanishes there are no fixed pentagon labels and at least three labels per pentagon lie outside transpositions. At the minimum there is a three-cycle and 26 transpositions per pentagon, giving fifteen long positions each.

```
L = 15H = 871,416,000
6N − 15L = 2,904,720,000
D + 3R ≥ 2,904,720,000 + hᵥ + 13L₃ + 7L₄ + 15L₇
```

Since D ≤ 72G we obtain R + 24G ≥ 968,240,000. In particular, if R vanishes there are at least 40,343,334 rectangles. At least one of the 92,625 bases carries 436 or more.

Excluding period five as well leaves only rectangles of four by six and six by six. Write Gᵢⱼ for the respective counts.

```
2G₄₆ + 3G₆₆ ≥ 121,030,000
```

# 15   Bounds for four and eight reversed steps

As in Study 884, Xᵣ counts directed starts with r steps reversed by one matching and at least five distinct labels visited. Wrapping is allowed. On each unpaired side of period five or six the reversing word has at least two changes. Each spoils three four-step starts, with at least four lost to the two distinct changes together. All eight-step starts fail.

```
X₄ + 4u ≤ V             X₈ + 5u ≤ V
```

A path has ak positions and satisfies 5ak ≤ 120 + 6b. This is immediate through length four. At five, at least one opposite period is at least seven, so b ≥ 5, covering both k values. At length six or more b = ak.

Charge the opposite high periods together with the corresponding closed readings to R, then include the R local high positions.

```
5V ≤ 120u + 5S + 11R
5X₄ ≤ 50L₅₆ + 5S + 11R
10X₈ ≤ 95L₅₆ + 10S + 22R
```

# 16   When only period six contributes to V

Suppose every claw position of period at least five has period six. Then V − X₈ = 6u and X₈ = 12z, with z counting unordered full pairs. Each unpaired side retains at most one four-step start.

Indeed, reversing four steps still visits five distinct labels, so the partner also has period six. Two starts overlap and force five successive reversed arcs in one table, hence a full mate.

```
S = 24G₄₆ + 72G₆₆
12z = X₈ ≤ S + 9L₅₆
2X₄ ≤ 2S + 19L₅₆
```

These inequalities depend on rectangle counts. Take the smaller of each estimate and the absolute bound of Study 884. We have yet to show that too few rectangles can exist to meet Section 14.

# 17   How much of a partition must break?

Allow arbitrary P. Study 884 takes 54 active branches at one centre. Each set of 56 children has eight blocks of six and two of four, with names fixed across branches. The 162 prescribed matchings all preserve the names.

Impose no structure on the 1,269 missing matchings. At least 88 percent of their edges must change block. The dark segment shows the forced minimum.

```
1,269 × 56 = 71,064
```

# 18   Counting neighbours of one block

Choose k children on each of m branches at a centre, giving a set A of size n = mk. Write e for its internal edge count. For all 3,192 children v let t(v) count neighbours in A.

Partition the children into A, the other children B on selected branches, and the children C on unused branches. Every child has exactly one neighbour on each other branch. Consequently

```
Σᴬ t = 2e       Σᴮ t = (m−1)n − 2e       Σᶜ t = (57−m)n
```

The square sum counts ordered pairs from A meeting at a child. Equal endpoints contribute 56. Distinct siblings meet only at their parent and contribute zero. Different branches give one common child for a nonadjacent pair and none for an adjacent pair.

```
Σ t² + 2e = n(56 + n − k)
```

# 19   Integer bounds on the square sum

For nonnegative integers t and q the product of t − q and t − q − 1 is nonnegative. Thus

```
t² ≥ (2q + 1)t − q(q + 1)
```

Use the three q values in each row for the three populations. Section 18 supplies population sizes and first moments. Substituting into the second moment bounds e. The last column gives the available square sum minus its integer minimum when e is raised by one.

```
m    k       A    B    C       e ≤      gap
54   4      10    3    3     1,089     −12
54   6      11    4    5     1,924      −6
57   4      10    3    —     1,170     −18
57   6      12    5    —     2,074      −6
```

For m equal to 54 and k six the three populations have 324, 2,700 and 168 points. The last three branches still contribute common neighbours even though their blocks were never named.

# 20   Mandatory crossings in a completion

Apply Section 19 separately to each of the ten names. Each edge preserving its name is counted once. The 54 branches have 80,136 edges between their sets of children. At most the following number preserve names.

```
8 × 1,924 + 2 × 1,089 = 17,570
80,136 − 17,570 = 62,566
```

The original 9,072 edges all preserve names. All 62,566 required crossings must therefore come from new matchings. At most 8,498 new edges can retain their names.

If all 57 branches at every centre are partitioned independently, the minimum number of crossings per centre is given below. Globally this gives at least 228,943,000 occurrences counted with centre, allowing repeated host edges.

```
1,596 × 56 − 8 × 2,074 − 2 × 1,170 = 70,444
```

# 21   Full pairs captured by one partition

Use the same ten names across all 57 branches. Count a full inverse pair as captured if the common branch pair uses whole six-blocks of the same name at both ends. Require nothing of the two other branches.

For one name each such branch pair requires six matching edges preserving that name. By Section 19 there are at most 345 such branch pairs. At a fixed point of the block an inverse pair uses two distinct successors.

Distinct pairs cannot reuse a successor by uniqueness of arc ownership. Only five successors are available, allowing at most two pairs per name and branch pair.

```
8 × 345 × 2 = 5,520
3,250 × 5,520 = 17,940,000
```

The partition can be optimized separately at each centre.

# 22   Pairs outside the chosen supports

Return to P = 0, L = 15H and period six at every position of period at least five. Sections 20–22 of Study 883 give the necessary condition

```
24z + 9L ≥ 6N          z ≥ 338,884,000
```

Even choosing the most favourable partition at every centre leaves at least the following number of full pairs outside the corresponding named blocks.

```
338,884,000 − 17,940,000 = 320,944,000
```

Covering every pair needs at least nineteen systems of partitions, each allowing independent choices at all centres. This uses a union bound and permits overlap.

Crossings may still participate in other full pairs. The remaining question is whether a child can change partners across overlapping supports while retaining the rectangles of Section 11.

# 23   Independent checks

check.py enumerates 950 path histograms and 253 nonconstant reverse words up to renaming. It separately minimizes each integer square sum. Periods at least seven form a single class, represented on long paths by a value at least the path length plus one.

examples.py checks all 64 return masks on three rows and six columns. The 27 without opposite returns give no Petersen copy in the partial graphs. All other 37 give copies. It also constructs the seven-column detour of Section 9.

At the 54 designated bases in Study 884 the program recovers 108 four by six and 432 six by six rectangles. It also verifies common-neighbour conditions on a 50-vertex regular graph of degree seven, then checks 2,100 instances of the corresponding moment identity.

# 24   What is formalized

P885.lean uses the Lean 4.19.0 standard library. Its 46 theorems cover path periods, a fifteen-edge Petersen witness, five returns, two-end charges, rectangle thresholds, integer moments and partition counts.

Extracting paths and unoriented rectangles from the host, assigning distinct returns to longer cycles, importing earlier core identities and deriving per-point counts from common neighbours still use paper arguments. Lean derives the corresponding conclusions from explicit matching and counting inputs.

Run these commands in the extracted archive. The second also compares pixel digests for all 48 pages. See the accompanying README.md for details.

```
sh replay.sh
PAGES=1 sh replay.sh
```

Section 13 is necessary. We have neither excluded every candidate nor constructed a Moore completion.
