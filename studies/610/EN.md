# Thirteen-vertex censuses and integral bounds on Petersen copies

Zijia Zhang · 2026-12-27 · Working paper. Research, writing and formalization assisted by ChatGPT.

Can one force even one Petersen copy without selecting a nonedge or a pentagon with exceptional symmetry? We give an exact answer for one specified system of linear counting equations. The distinction between a feasible collection of counts and a host graph runs through the argument.

Consider a strongly regular graph with parameters (3250,57,0,1). The census covers 75,332 isomorphism types of positive order at most thirteen with no triangles or quadrangles. Seven unlabelled counts determine every induced embedding number. Nonnegativity and integrality reduce to thirteen irredundant inequalities.

Saturating the bound for one cubic graph of order twelve forces the Petersen count to be one modulo three. With the six auxiliary counts free, every integer from zero to 266266000 survives. We identify the loss of information, give four tests for positivity and exhibit the entire 56-diagram derivation of necessity.

## 1   Which equations test a zero count?

P counts vertex sets inducing the Petersen graph. Adding any edge to that graph produces a triangle since its diameter is two. Thus ordinary copies coincide with induced copies here. We use T=266266000 as a scale, without assuming that a host exists or that an extremal count is attainable.

Kovacikova's thesis shows that the counts on ten vertices depend only on P. Do additional orders restrict P, or do they also supply new degrees of freedom? We specify the equations before drawing any inference from a failed search for a positive bound.

For a labelled pattern H, N(H) counts injections preserving both adjacency and nonadjacency. It is constant on isomorphism classes. The empty graph has count one, forbidden cycles give zero, and every other count is a nonnegative integer multiple of the automorphism order. To add one label, prescribe adjacency to at most two old vertices and sum over all exact neighbourhoods. Use every parent and every admissible prescription.

Call such a table compatible. It does not identify host vertices across embeddings or impose products of embedding counts. These are two sources of information lost in the projection. Sufficiency throughout concerns compatible tables. Necessity applies to every hypothetical host.

## 2   Extension and admissible masks

Fix an induced embedding of H. Any two old neighbours of a new vertex must be at distance at least three in H, allowing infinite distance. Otherwise a triangle or a quadrangle results. Conversely this condition excludes every new short cycle, as any such cycle uses the added vertex. It makes no claim of embeddability.

Let R satisfy the same distance rule. Write H[S] for H augmented with a new vertex adjacent precisely to S among the old labels. The weight w counts available new vertices for one parent embedding under the prescription R alone.

    w(empty) = 3250 - |H|
    w({u}) = 57 - deg_H(u)
    w({u,v}) = 1

For the empty set only the used vertices are forbidden. At a singleton remove the neighbours already present. For a pair, the unique common neighbour is outside the parent by admissibility. A forbidden pair has zero available vertices and gives a vacuous equation.

    N(H[R]) = w(R) N(H) - sum_{S strictly containing R} N(H[S])

The sum is over admissible masks. Distinct masks producing isomorphic children must be deducted separately because the old labels are fixed. Adding an isolated vertex to a nonedge, for instance, subtracts two copies of the one-edge pattern and one path of length two. This explains the repeated term in row 14.

## 3   Why elimination terminates

Order patterns by increasing number of vertices and then decreasing number of edges. Delete any vertex of degree at most two, prescribing its old neighbours. Every strict superset increases the number of edges, so every term on the right is available. Isolates and disconnected patterns require no exceptions.

For minimum degree at least three, the depth-two tree at a vertex of degree r has at least 1+3r distinct vertices. This excludes free coordinates below order ten. At order eleven it forces cubic regularity, impossible by the degree sum. At order ten every depth-two tree fills the graph.

The ten-vertex tree has three sibling pairs of leaves. The residual graph on the leaves is two-regular, hence a hexagon by girth. Siblings are opposite, since distance one or two closes a forbidden cycle. This identifies the unique ten-vertex base. Enumeration gives two cubic types at twelve and four types of minimum degree at least three at thirteen.

Elimination solves for every nonbase count. It does not by itself prove independence of the seven parameters. Alternative low-degree deletions might impose hidden linear constraints. Comparing coefficient vectors over all admissible parent-prescription pairs produces no nonzero residual.

## 4   Seven coordinates and the main theorem

Labels in the atlas start at zero. The third column is the automorphism order. Coordinates count unlabelled copies, so multiply by that order for the labelled N used in the atlas. B and E have equal automorphism orders and different vertex counts.

    coordinate    row    aut    order
    P              0     120      10
    A              1      18      12
    B              4      16      12
    C              2      18      13
    D              5       4      13
    E              6      16      13
    F              7       8      13

Theorem 1. An integral septuple extends uniquely to a compatible census through thirteen exactly under the following conditions. The seven basic inequalities require P, A-C, B, C, D, E and F individually nonnegative. Six further inequalities complete the list.

    20P + 3C             <= 20T                  (I)
    2B + 4E              <= 795T + 15P           (II)
    3(A-C)               <= 1060T + 20P          (III)
    D                    <= 1560T + 60P          (IV)
    4F                   <= 3120T + 120P + 9C    (V)
    9A + 2D              <= 3240T                (VI)

All thirteen inequalities are indispensable. An appendix supplies an integral point strictly violating each one while satisfying all others strictly. For the real relaxation, the point (4,20,10,10,10,10,10) times T/10 satisfies all strictly. The segment to each violating point therefore exhibits a relatively open six-dimensional facet.

## 5   Reading necessity from the 56 rows

Write N followed by an atlas index for a labelled count. Each nonbase row applies the extension formula once and substitutes previously evaluated rows. Row 25 follows the chain N16 through N21 and removes first a Petersen completion and then a C completion from the same initial mass.

    N16 = N21 = 120T
    N22 = 120(T-P)       N25 = 120(T-P) - 18C
    N3 = 18(A-C)

Row 37 has two distinct extra masks of type E. Subtracting just once would change the coefficient four in II to two. In row 53, subtracting row 25 makes the coefficient of C positive. These two signs and multiplicities matter at the boundary.

    N37 = 8(795T + 15P - 2B - 4E)
    N41 = 6(1060T + 20P - 3A + 3C)
    N50 = 4(1560T + 60P - D)
    N53 = 2(3120T + 120P + 9C - 4F)
    N55 = 2(3240T - 9A - 2D)

Nonnegativity here and at N25 gives the six upper constraints. The signs come from the bases and row 3. This direction needs only the atlas, independently of exhaustive enumeration at order thirteen.

## 6   Sufficiency and divisibility

Record an eight-entry integer vector for each type. The constant comes first, followed by the coefficients of P through F. The empty graph has constant one and zero slopes. Each base has just its automorphism order in the corresponding column. All subsequent operations are integer additions, subtractions and multiplication by extension weights.

Each of the eight entries is checked for divisibility by the automorphism order of its type. Unlike substitution at selected points, this includes every integral parameter vector at once. Checking just the constant would miss a half-integral value that appears only when P changes parity.

As a normalization check, divide each vector by its own group order and sum within an order. The constant must be the corresponding binomial coefficient on 3250 points and the seven slopes must vanish. This can expose missing or repeated types but cannot replace equation-by-equation verification.

## 7   Reduction to 44 exceptional directions

Put X=A-C and order z as (P,X,B,C,D,E,F). The thirteen constraints imply the componentwise bound 6z <= T u below. II bounds B and E, VI bounds A and D, and elimination between I and V bounds F.

    u = (6,2160,2430,40,9720,1215,4860)
    6(k + v.z) >= 6k + T sum_i min(0,v_i) u_i

A nonnegative right side settles a row immediately. The box misses 107 rows, four of order twelve and 103 of order thirteen. Divide the eight integers by their positive greatest common divisor, preserving sign. Exactly 44 exceptional directions remain. Deducing each from the thirteen constraints completes sufficiency.

For example, the negative terms of (95855760000,0,-1,0,-1,0,0,0) combine to -A. The box allows simultaneous separate maxima of X and C, and fails. VI with nonnegative D gives A at most 360T at once. Failure of the filter alone does not discover a new constraint.

## 8   Four lower bounds and a converse

Fix A through F. Let L be the maximum of the following five entries and U the upper endpoint. All ceilings are over rationals, including the convention of rounding negative numbers toward positive infinity.

    L = max(0, ceil((2B+4E-795T)/15),
            ceil((3A-3C-1060T)/20), ceil((D-1560T)/60),
            ceil((4F-9C-3120T)/120))
    U = floor((20T-3C)/20)

Theorem 2. For nonnegative auxiliary counts with C at most A and VI valid, the allowed P are precisely the integers from L through U. When the interval is nonempty the six counts exclude zero exactly when at least one of the four numerators is strictly positive.

Proof. Rearranging II through V gives four one-sided bounds. I gives only an upper bound and VI is independent of P. Conversely multiply by the positive denominators for any integer in the interval to recover Theorem 1. If L exceeds U, the six counts are inconsistent and no positive bound should be reported from them.

Take B=105840735001 with the other five auxiliaries zero. The first numerator is two and the rest are nonpositive, so the minimum is one. Decreasing B by one restores feasibility of zero. The example distinguishes strict from weak tests in an implementation.

## 9   Projecting away C

Suppose only P, A, B, D, E and F are accessible. Retain the integral endpoints. III and V give two lower bounds on C, to be combined with zero. I and A bound C from above.

    l = max(0, A-floor((1060T+20P)/3),
            ceil((4F-3120T-120P)/9))
    u = min(A, floor(20(T-P)/3))

Require the six given numbers nonnegative and impose II, IV and VI. Then l at most u is necessary and sufficient. Each integer C in the interval gives one table, hence the number of tables is max(0,u-l+1). Uniqueness requires coincident endpoints. Feasibility of the real relaxation alone does not decide it.

For instance set A=360T, P=0 and B=D=E=F=0. In the real system C=20T/3 makes I and III tight simultaneously. Since T is one modulo three, C is not integral. The resulting obstruction cannot be seen by real optimization.

## 10   Two simultaneously sharp integral envelopes

Let r be the least nonnegative residue of 20(T-P) modulo three. Round I and III down separately. Their numerators add to 1080T, so a nonzero residue costs one unit. Substituting the integral cap from I into V gives a second exact expression.

    A <= 360T - [r != 0]
    F <= 795T + 15P - r

The second correction is initially the ceiling of 3r/4, equal to r in each of the cases zero, one and two. Eliminating C over the reals before rounding would lose the entire correction.

Theorem 3. Fix any integer P from zero through T. Set C to the floor of 20(T-P)/3, take B=D=E=0 and set A and F to the two displayed upper limits. Substitution in I through VI gives a compatible table. Both bounds therefore hold with equality in a single table.

At P=0 the endpoint has C=1775106666, A=95855759999 and F=211681469998. Changing P to one allows C=1775106660 and A=95855760000. A real graph attaining the latter count would necessarily contain a Petersen graph. No such graph is constructed here.

## 11   Stability near the boundary

If A is at least 360T-s, substituting in VI gives 2D at most 9s. Adding I and III bounds their total slack by 3s. Write q=20(T-P)-3C.

    0 <= q <= 3s          2D <= 9s
    F >= 795T + 15P - t   implies   3q <= 4t

Rewrite the right side of V as 3180T+60P-3q to obtain the last implication. The two near-extremal observations therefore combine. With s=1 and P=0, the only possible q is two, D is at most four, and t must be at least two.

At s=0, D vanishes and 3C=20(T-P), forcing P congruent to T modulo three. This congruence comes from equality in two distinct extension processes. The automorphism order of the Petersen graph alone does not give it.

## 12   What survived at zero?

Set all six auxiliary coordinates to zero and let P be any integer from zero to T. All tests hold, giving the simplest family of compatible tables. No linear combination of these equations, nor iterated rounding based solely on integrality already imposed here, can give an unconditional positive lower bound.

This explains a danger in increasing the order alone. The thirteenth layer introduces new parameters, and each table sums over all parent embeddings of a given type. If a putative table requires incompatible choices at one specific embedding, summation may mask the contradiction.

One finer test keeps the joint law of completions at a fixed parent. In atlas row 37 the two E masks are mutually exclusive for a given embedding. Intersecting them separately with events for the common neighbour of a different prescribed pair can retain information missing from a single row total.

## 13   Evidence and verification boundary

The program starts with the empty graph and adjoins every admissible neighbourhood, using canonical labelling by nauty to merge isomorphic types. Deleting a final vertex returns to the preceding layer, which proves coverage by induction. Generation order does not determine deletion order in the proof. Each layer is solved in descending edge order and checked against every parent-prescription relation.

Columns give order, number of types, parent-mask pairs, rows zero at the origin, rows with nonzero P coefficient and rows missed by the box. At the origin all seven coordinates vanish. The last two columns measure different properties.

     n   types      masks    zero   slope   missed
     1       1          1       0       0      0
     2       2          2       0       0      0
     3       3          7       0       0      0
     4       6         18       0       0      0
     5      11         56       0       0      0
     6      23        153       0       0      0
     7      48        467       0       0      0
     8     114       1369       0       0      0
     9     293       4401       0       0      0
    10     869      14726       1     274      0
    11    2963      55090       2    1621      0
    12   12066     230446      10    9000      4
    13   58933    1130396      47   52078    103

Lean proves the three candidate counts, the interchange of finite sums and the subtraction identity. Given the 56 diagram equations and nonnegativity, it derives the thirteen constraints row by row. It proves both projections, integral envelopes, positivity tests, stability, independence, the box lemma and all 44 exceptions.

The passage from an abstract graph to the particular 56 equations uses the atlas and an independent backtracking check. Full enumeration, group-order divisibility and coverage of the box classification are computational checks as well. These links have not all been internalized in the Lean kernel. The archive specifies versions and replay commands.

## 14   Sources and replay

K. Kovacikova, Induced Subgraphs in Strongly Regular Graphs, arXiv:1812.05353. The ten-vertex problem motivates the calculation. The first ten levels are recomputed independently.

B. D. McKay and A. Piperno, Practical graph isomorphism, II, Journal of Symbolic Computation 60 (2014), 94-112. Canonical labelling is accessed through pynauty.

Series volume XI derives the same cap on P by counting hexagons. This paper recovers the cap without colouring assumptions. Run sh replay.sh in the extracted directory with Lean 4.19.0, Python 3.12 and pynauty 2.8.8.1.

## Appendix A   Thirteen independence certificates

Each row gives a constraint number, septuple and slack in units of T/10. Indices start at zero. The first seven follow the basic conditions of Section 4 and the last six correspond to I through VI.

    ID      P     A     B    C      D    E     F     slack
     0     -1    20    10   10     10   10    10        -1
     1      4     8    10   10     10   10    10        -2
     2      4    20    -1   10     10   10    10        -1
     3      4    20    10   -1     10   10    10        -1
     4      4    20    10   10     -1   10    10        -1
     5      4    20    10   10     10   -1    10        -1
     6      4    20    10   10     10   10    -1        -1
     7      9    20    10   10     10   10    10       -10
     8      4    20  4050   10     10   10    10      -130
     9      1  3560    10   10     10   10    10       -30
    10      1    20    10   10  15700   10    10       -40
    11      1    20    10   10     10   10  8000      -590
    12      9    20    10    5  16130   10    10       -40

## Appendix B   Reading the atlas

Each m lists adjacency masks in label order. Delete the red vertex u, compact the remaining labels in order and read R in these compact labels. The images in the parent are listed by pi. Each plus line specifies an extra full mask for the added vertex and its target index. These are subtractions. Unmarked crossings are not vertices.

Use the atlas to check the six key inequalities independently. The witness.json file records the full isomorphism from each extra mask to its target.

### N00    /    Order 10     Edges 15     Aut 120

    m  14 49 577 385 322 642 148 104 536 292
    N0 = 120P
    Base pattern
    N / Aut = P

### N01    /    Order 12     Edges 18     Aut 18

    m  14 1089 2177 769 2624 1408 146 100 2088 1048 546 276
    N1 = 18A
    Base pattern
    N / Aut = A

### N02    /    Order 13     Edges 21     Aut 18

    m  1030 4225 2305 1184 1344 4168 2096 2058 4116 7168 537 708 802
    N2 = 18C
    Base pattern
    N / Aut = C

### N03    /    Order 13     Edges 20     Aut 6

    m  6144 176 1296 592 14 2114 4136 5122 4612 2312 2180 1569 449
    N3 = 1 N1 - N2
         = 18A - 18C
    u = 0     H = N1
    R = {10, 11}
    pi = 1,2,3,0,10,9,6,11,8,7,5,4
    + 3080  ->  N2
    N / Aut = 3A - 3C

### N04    /    Order 12     Edges 18     Aut 16

    m  14 2113 641 1281 3200 2816 386 84 104 1060 536 50
    N4 = 16B
    Base pattern
    N / Aut = B

### N05    /    Order 13     Edges 20     Aut 4

    m  4144 4864 6208 5248 2305 1537 1284 2568 82 162 104 148 15
    N5 = 4D
    Base pattern
    N / Aut = D

### N06    /    Order 13     Edges 20     Aut 16

    m  4144 5376 6656 4288 769 3073 2312 1544 82 148 162 100 15
    N6 = 16E
    Base pattern
    N / Aut = E

### N07    /    Order 13     Edges 20     Aut 8

    m  4144 7168 4416 4736 2561 1281 1156 2120 548 280 98 146 15
    N7 = 8F
    Base pattern
    N / Aut = F

### N08    /    Order 0     Edges 0     Aut 1

    m  -
    N8 = 1
    Normalization
    N / Aut = 1

### N09    /    Order 1     Edges 0     Aut 1

    m  0
    N9 = 3250 N8
         = 3250
    u = 0     H = N8
    R = {}
    pi = 
    No extra masks
    N / Aut = 3250

### N10    /    Order 2     Edges 1     Aut 2

    m  2 1
    N10 = 57 N9
         = 185250
    u = 0     H = N9
    R = {0}
    pi = 0
    No extra masks
    N / Aut = 92625

### N11    /    Order 2     Edges 0     Aut 2

    m  0 0
    N11 = 3249 N9 - N10
         = 10374000
    u = 0     H = N9
    R = {}
    pi = 0
    + 1  ->  N10
    N / Aut = 5187000

### N12    /    Order 3     Edges 2     Aut 2

    m  4 4 3
    N12 = 1 N11
         = 10374000
    u = 2     H = N11
    R = {0, 1}
    pi = 0,1
    No extra masks
    N / Aut = 5187000

### N13    /    Order 3     Edges 1     Aut 2

    m  0 4 2
    N13 = 57 N11 - N12
         = 580944000
    u = 1     H = N11
    R = {1}
    pi = 0,1
    + 3  ->  N12
    N / Aut = 290472000

### N14    /    Order 3     Edges 0     Aut 6

    m  0 0 0
    N14 = 3248 N11 - N13 - N12 - N13
         = 32522490000
    u = 0     H = N11
    R = {}
    pi = 0,1
    + 1  ->  N13
    + 2  ->  N13
    + 3  ->  N12
    N / Aut = 5420415000

### N15    /    Order 4     Edges 3     Aut 6

    m  8 8 8 7
    N15 = 55 N12
         = 570570000
    u = 0     H = N12
    R = {2}
    pi = 0,1,2
    No extra masks
    N / Aut = 95095000

### N16    /    Order 4     Edges 2     Aut 2

    m  0 8 8 6
    N16 = 1 N14 - N15
         = 31951920000
    u = 3     H = N14
    R = {1, 2}
    pi = 0,1,2
    + 7  ->  N15
    N / Aut = 15975960000

### N17    /    Order 5     Edges 4     Aut 2

    m  8 16 24 5 6
    N17 = 1 N16
         = 31951920000
    u = 3     H = N16
    R = {0, 2}
    pi = 0,1,2,3
    No extra masks
    N / Aut = 15975960000

### N18    /    Order 6     Edges 6     Aut 12

    m  6 17 33 48 10 12
    N18 = 1 N17
         = 31951920000
    u = 0     H = N17
    R = {0, 1}
    pi = 0,1,2,3,4
    No extra masks
    N / Aut = 2662660000

### N19    /    Order 7     Edges 8     Aut 4

    m  34 65 72 36 96 25 22
    N19 = 1 N18
         = 31951920000
    u = 4     H = N18
    R = {4, 5}
    pi = 0,1,3,5,2,4
    No extra masks
    N / Aut = 7987980000

### N20    /    Order 8     Edges 10     Aut 8

    m  48 80 160 192 131 69 42 28
    N20 = 1 N19
         = 31951920000
    u = 0     H = N19
    R = {3, 4}
    pi = 0,2,4,1,3,5,6
    No extra masks
    N / Aut = 3993990000

### N21    /    Order 9     Edges 12     Aut 12

    m  24 288 192 161 321 74 52 268 146
    N21 = 1 N20
         = 31951920000
    u = 0     H = N20
    R = {2, 3}
    pi = 0,3,1,2,4,7,6,5
    No extra masks
    N / Aut = 2662660000

### N22    /    Order 10     Edges 14     Aut 8

    m  576 384 208 352 772 648 13 38 26 49
    N22 = 1 N21 - N0
         = 31951920000 - 120P
    u = 0     H = N21
    R = {5, 8}
    pi = 2,3,4,5,8,0,7,6,1
    + 289  ->  N0
    N / Aut = 3993990000 - 15P

### N23    /    Order 11     Edges 16     Aut 4

    m  1536 1280 1104 1184 292 536 644 328 146 97 15
    N23 = 1 N22
         = 31951920000 - 120P
    u = 0     H = N22
    R = {8, 9}
    pi = 0,2,3,4,8,7,5,9,1,6
    No extra masks
    N / Aut = 7987980000 - 30P

### N24    /    Order 12     Edges 18     Aut 2

    m  2304 1536 3104 2128 1160 196 296 560 1089 2178 278 525
    N24 = 1 N23
         = 31951920000 - 120P
    u = 0     H = N23
    R = {7, 10}
    pi = 1,2,5,3,6,9,7,0,8,10,4
    No extra masks
    N / Aut = 15975960000 - 60P

### N25    /    Order 13     Edges 20     Aut 2

    m  6 4609 3073 6208 4256 2320 392 592 1120 2178 4356 556 1050
    N25 = 1 N24 - N2
         = 31951920000 - 120P - 18C
    u = 0     H = N24
    R = {0, 1}
    pi = 0,1,2,3,4,5,6,7,8,9,10,11
    + 35  ->  N2
    N / Aut = 15975960000 - 60P - 9C

### N26    /    Order 4     Edges 1     Aut 4

    m  0 0 8 4
    N26 = 57 N14 - N16 - N15 - N16
         = 1789307520000
    u = 2     H = N14
    R = {2}
    pi = 0,1,2
    + 5  ->  N16
    + 6  ->  N16
    + 7  ->  N15
    N / Aut = 447326880000

### N27    /    Order 5     Edges 4     Aut 2

    m  16 16 8 20 11
    N27 = 1 N16
         = 31951920000
    u = 3     H = N16
    R = {2, 3}
    pi = 1,2,0,3
    No extra masks
    N / Aut = 15975960000

### N28    /    Order 5     Edges 3     Aut 2

    m  0 8 16 18 12
    N28 = 1 N26 - N27
         = 1757355600000
    u = 3     H = N26
    R = {1, 3}
    pi = 0,1,2,3
    + 11  ->  N27
    N / Aut = 878677800000

### N29    /    Order 6     Edges 6     Aut 2

    m  32 40 48 18 12 7
    N29 = 1 N17
         = 31951920000
    u = 1     H = N17
    R = {2, 4}
    pi = 1,2,0,3,4
    No extra masks
    N / Aut = 15975960000

### N30    /    Order 6     Edges 5     Aut 10

    m  0 12 18 34 36 24
    N30 = 1 N28 - N29
         = 1725403680000
    u = 1     H = N28
    R = {1, 2}
    pi = 0,1,2,3,4
    + 7  ->  N29
    N / Aut = 172540368000

### N31    /    Order 7     Edges 7     Aut 2

    m  2 65 80 96 36 24 14
    N31 = 1 N30
         = 1725403680000
    u = 1     H = N30
    R = {0, 5}
    pi = 0,1,5,2,4,3
    No extra masks
    N / Aut = 862701840000

### N32    /    Order 8     Edges 9     Aut 4

    m  20 40 65 130 129 66 164 88
    N32 = 1 N31
         = 1725403680000
    u = 2     H = N31
    R = {0, 5}
    pi = 0,4,2,1,5,3,6
    No extra masks
    N / Aut = 431350920000

### N33    /    Order 9     Edges 11     Aut 2

    m  36 72 129 258 96 273 146 324 168
    N33 = 1 N32
         = 1725403680000
    u = 4     H = N32
    R = {4, 5}
    pi = 0,1,2,3,4,5,6,7
    No extra masks
    N / Aut = 862701840000

### N34    /    Order 10     Edges 13     Aut 8

    m  192 320 640 768 608 400 19 37 42 28
    N34 = 1 N33 - N22
         = 1693451760000 + 120P
    u = 0     H = N33
    R = {5, 6}
    pi = 0,1,4,7,8,2,3,5,6
    + 100  ->  N22
    N / Aut = 211681470000 + 15P

### N35    /    Order 11     Edges 15     Aut 4

    m  640 1280 96 400 1544 1156 772 41 74 81 50
    N35 = 1 N34
         = 1693451760000 + 120P
    u = 2     H = N34
    R = {4, 5}
    pi = 0,3,4,5,1,2,6,9,7,8
    No extra masks
    N / Aut = 423362940000 + 30P

### N36    /    Order 12     Edges 17     Aut 8

    m  1280 2560 152 100 772 2312 1544 3076 49 82 193 162
    N36 = 1 N35 - N4
         = 1693451760000 + 120P - 16B
    u = 0     H = N35
    R = {7, 9}
    pi = 2,3,4,7,9,10,8,0,5,1,6
    + 641  ->  N4
    N / Aut = 211681470000 + 15P - 2B

### N37    /    Order 13     Edges 19     Aut 8

    m  6 2561 5121 304 200 1544 4624 3088 6152 98 164 386 324
    N37 = 1 N36 - N6 - N6
         = 1693451760000 + 120P - 16B - 32E
    u = 0     H = N36
    R = {0, 1}
    pi = 0,1,2,3,4,5,6,7,8,9,10,11
    + 7  ->  N6
    + 11  ->  N6
    N / Aut = 211681470000 + 15P - 2B - 4E

### N38    /    Order 10     Edges 13     Aut 2

    m  384 640 320 544 224 280 532 19 37 74
    N38 = 1 N33
         = 1725403680000
    u = 0     H = N33
    R = {6, 7}
    pi = 0,3,4,7,6,8,2,1,5
    No extra masks
    N / Aut = 862701840000

### N39    /    Order 11     Edges 15     Aut 2

    m  384 1056 576 1168 776 642 1284 41 81 52 74
    N39 = 1 N38
         = 1725403680000
    u = 1     H = N38
    R = {4, 9}
    pi = 2,1,5,4,0,9,8,6,7,3
    No extra masks
    N / Aut = 862701840000

### N40    /    Order 12     Edges 17     Aut 2

    m  768 3072 536 292 1092 2184 2320 1568 73 133 146 98
    N40 = 1 N39 - N1
         = 1725403680000 - 18A
    u = 1     H = N39
    R = {9, 10}
    pi = 0,3,4,10,9,6,5,8,7,1,2
    + 1537  ->  N1
    N / Aut = 862701840000 - 9A

### N41    /    Order 13     Edges 19     Aut 1

    m  4608 36 4226 5152 6400 74 416 2116 1104 3073 776 656 29
    N41 = 1 N40 - N25
         = 1693451760000 + 120P - 18A + 18C
    u = 0     H = N40
    R = {8, 11}
    pi = 1,10,6,2,11,5,7,3,0,8,9,4
    + 2336  ->  N25
    N / Aut = 1693451760000 + 120P - 18A + 18C

### N42    /    Order 8     Edges 9     Aut 1

    m  32 160 144 192 68 67 56 14
    N42 = 1 N31
         = 1725403680000
    u = 1     H = N31
    R = {4, 6}
    pi = 0,5,2,3,1,6,4
    No extra masks
    N / Aut = 1725403680000

### N43    /    Order 9     Edges 11     Aut 2

    m  16 160 320 384 97 274 148 74 44
    N43 = 1 N42
         = 1725403680000
    u = 1     H = N42
    R = {4, 6}
    pi = 0,3,2,5,1,6,4,7
    No extra masks
    N / Aut = 862701840000

### N44    /    Order 10     Edges 13     Aut 2

    m  544 576 264 132 896 193 290 56 84 19
    N44 = 1 N43 - N22
         = 1693451760000 + 120P
    u = 2     H = N43
    R = {2, 7}
    pi = 2,3,0,5,6,7,4,1,8
    + 133  ->  N22
    N / Aut = 846725880000 + 60P

### N45    /    Order 11     Edges 15     Aut 1

    m  1536 1280 192 1104 648 832 44 276 162 49 11
    N45 = 1 N44
         = 1693451760000 + 120P
    u = 1     H = N44
    R = {7, 9}
    pi = 2,0,7,4,6,5,9,1,8,3
    No extra masks
    N / Aut = 1693451760000 + 120P

### N46    /    Order 12     Edges 17     Aut 1

    m  2112 160 1032 2308 3200 2562 385 82 584 1312 532 57
    N46 = 1 N45
         = 1693451760000 + 120P
    u = 0     H = N45
    R = {5, 10}
    pi = 0,2,7,3,9,1,10,8,5,6,4
    No extra masks
    N / Aut = 1693451760000 + 120P

### N47    /    Order 11     Edges 16     Aut 8

    m  6 1153 769 416 704 1544 1296 26 76 52 98
    N47 = 1 N22
         = 31951920000 - 120P
    u = 0     H = N22
    R = {0, 1}
    pi = 0,1,2,3,4,5,6,7,8,9
    No extra masks
    N / Aut = 3993990000 - 15P

### N48    /    Order 12     Edges 18     Aut 2

    m  2064 3584 2208 2368 97 532 1048 1284 648 290 194 15
    N48 = 1 N47
         = 31951920000 - 120P
    u = 0     H = N47
    R = {3, 10}
    pi = 3,10,9,0,1,2,6,4,7,8,5
    No extra masks
    N / Aut = 15975960000 - 60P

### N49    /    Order 13     Edges 20     Aut 1

    m  2050 4129 7168 4672 4480 194 1064 2096 1552 2312 324 645 30
    N49 = 1 N48
         = 31951920000 - 120P
    u = 0     H = N48
    R = {0, 10}
    pi = 0,1,2,3,4,5,6,8,7,9,10,11
    No extra masks
    N / Aut = 31951920000 - 120P

### N50    /    Order 13     Edges 19     Aut 2

    m  2080 1040 6400 5632 4162 4225 400 608 1092 2184 266 517 60
    N50 = 1 N46 - N5 - N49
         = 1661499840000 + 240P - 4D
    u = 0     H = N46
    R = {4, 10}
    pi = 2,5,4,3,0,8,6,9,7,10,1,11
    + 1041  ->  N5
    + 1552  ->  N49
    N / Aut = 830749920000 + 120P - 2D

### N51    /    Order 11     Edges 15     Aut 2

    m  1280 1536 192 1072 392 584 292 532 81 162 11
    N51 = 1 N44
         = 1693451760000 + 120P
    u = 0     H = N44
    R = {7, 9}
    pi = 2,1,7,5,4,9,6,0,8,3
    No extra masks
    N / Aut = 846725880000 + 60P

### N52    /    Order 12     Edges 17     Aut 1

    m  2112 144 1032 2308 3074 2688 385 98 584 1312 532 57
    N52 = 1 N51
         = 1693451760000 + 120P
    u = 0     H = N51
    R = {5, 10}
    pi = 1,2,6,9,3,0,10,8,4,7,5
    No extra masks
    N / Aut = 1693451760000 + 120P

### N53    /    Order 13     Edges 19     Aut 2

    m  1040 2080 7168 4864 4161 4226 656 352 2184 1096 517 262 60
    N53 = 1 N52 - N7 - N25
         = 1661499840000 + 240P + 18C - 8F
    u = 0     H = N52
    R = {3, 9}
    pi = 2,4,5,0,3,6,8,9,7,1,10,11
    + 521  ->  N7
    + 648  ->  N25
    N / Aut = 830749920000 + 120P + 9C - 4F

### N54    /    Order 12     Edges 17     Aut 2

    m  2304 1536 56 2116 1156 772 1288 2576 97 162 82 137
    N54 = 1 N39 - N1
         = 1725403680000 - 18A
    u = 0     H = N39
    R = {7, 10}
    pi = 2,3,7,4,10,5,8,1,6,9,0
    + 1153  ->  N1
    N / Aut = 862701840000 - 9A

### N55    /    Order 13     Edges 19     Aut 2

    m  6 4609 3073 112 4232 2312 1544 2576 5152 194 324 164 274
    N55 = 1 N54 - N5
         = 1725403680000 - 18A - 4D
    u = 0     H = N54
    R = {0, 1}
    pi = 0,1,2,3,4,5,6,7,8,9,10,11
    + 7  ->  N5
    N / Aut = 862701840000 - 9A - 2D

## Positive combinations for the 44 exceptions

Use X=A-C. The symbols s0 to s12 are the slacks of Appendix A and s13=T. Read each equality coefficient by coefficient. Indices match the special lemmas in Lean.

    00  20T - 20P - 3C = s7
    01  360T - X - C = (2/9) s4 + (1/9) s12
    02  795T + 15P - 2B - 4E = s8
    03  795T + 15P - 2B - 2E = 2 s5 + s8
    04  795T + 15P - 2B = 4 s5 + s8
    05  795T + 15P - F = (3/4) s7 + (1/4) s11
    06  1060T + 20P - 3X = s9
    07  1560T + 60P - D = s10
    08  1590T + 30P - D = (9/4) s1 + (9/4) s3 + (1/2) s10 + (1/4) s12
    09  3120T + 120P + 9C - 4F = s11
    10  3240T - 9X - 9C - 2D = s12

## Positive combinations for the 44 exceptions

Use X=A-C. The symbols s0 to s12 are the slacks of Appendix A and s13=T. Read each equality coefficient by coefficient. Indices match the special lemmas in Lean.

    11  4080T - 4080P - C = 611 s3 + 204 s7
    12  17340T - 17340P - C = 2600 s3 + 867 s7
    13  17680T - 17680P - C = 2651 s3 + 884 s7
    14  18380T - 18380P - C = 2756 s3 + 919 s7
    15  19875T + 375P - 50B + 2E = 102 s5 + 25 s8
    16  20670T + 390P - 52B + E = 105 s5 + 26 s8
    17  24980T - 24980P - 3C = 3744 s3 + 1249 s7
    18  26540T - 26540P - 3C = 3978 s3 + 1327 s7
    19  52000T - 52000P - 3C = 7797 s3 + 2600 s7
    20  54020T - 20P - 150X - 153C = (100/3) s4 + s7 + (50/3) s12
    21  54080T - 54080P - 3C = 8109 s3 + 2704 s7

## Positive combinations for the 44 exceptions

Use X=A-C. The symbols s0 to s12 are the slacks of Appendix A and s13=T. Read each equality coefficient by coefficient. Indices match the special lemmas in Lean.

    22  54100T - 54100P - 3C = 8112 s3 + 2705 s7
    23  55100T - 20P - 153X - 156C = 34 s4 + s7 + 17 s12
    24  56180T - 20P - 156X - 159C = (104/3) s4 + s7 + (52/3) s12
    25  81000T - 225X - 225C + D = 51 s4 + 25 s12
    26  84240T - 234X - 234C + D = 53 s4 + 26 s12
    27  211002T + 3P - 521B = (23427/40) s3 + 1042 s5 + (7809/40) s7 + (521/2) s8
    28  2070975T + 39075P - 5210B - 4E = 10416 s5 + 2605 s8
    29  2813380T + 20P - 7815X - 7812C = 1736 s4 + s9 + 868 s12
    30  4890200T - 4890200P - C = 733529 s3 + 244510 s7
    31  8440140T + 60P - 23445X - 23436C - 2D = 5206 s4 + 3 s9 + 2604 s12
    32  11518180T - 11518180P - C = 1727726 s3 + 575909 s7

## Positive combinations for the 44 exceptions

Use X=A-C. The symbols s0 to s12 are the slacks of Appendix A and s13=T. Read each equality coefficient by coefficient. Indices match the special lemmas in Lean.

    33  15949720T - 15949720P - 3C = 2392455 s3 + 797486 s7
    34  23027500T - 23027500P - C = 3454124 s3 + 1151375 s7
    35  32486480T - 32486480P - 3C = 4872969 s3 + 1624324 s7
    36  33212680T - 33212680P - 3C = 4981899 s3 + 1660634 s7
    37  34514230T - 34514230P - 3C = (10354263/2) s3 + (3451423/2) s7
    38  70436060T - 70436060P - 3C = 10565406 s3 + 3521803 s7
    39  71790700T - 71790700P - 3C = 10768602 s3 + 3589535 s7
    40  143527280T - 143527280P - 3C = 21529089 s3 + 7176364 s7
    41  143580340T - 143580340P - 3C = 21537048 s3 + 7179017 s7
    42  146285360T - 146285360P - 3C = 21942801 s3 + 7314268 s7
    43  15594052105T - 15594052105P - 3C = (9356431251/4) s3 + (3118810421/4) s7


