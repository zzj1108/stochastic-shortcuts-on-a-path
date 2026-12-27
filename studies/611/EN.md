# Integral projection at order fourteen and four lower bounds on Petersen copies

Zijia Zhang · 2026-12-27 · Working paper. Research, writing and formalization assisted by ChatGPT.

Let P count Petersen copies in a hypothetical degree-57 Moore graph of diameter two. Let A and B count the two induced cubic patterns of order twelve and E an induced pattern of order thirteen. We determine the integral projection of the full order-fourteen single-vertex extension census onto these four coordinates.

If A reaches 95855760000, P is four modulo six, hence at least four. With P zero, A is at most 95855759998, and attaining this latter bound confines B to four consecutive integers. Given compatible A, B and E, four linear inequalities and an integral boundary test decide whether zero survives.

Necessity uses 92 labelled diagrams. The reverse construction needs only nine coordinates among thirty bases. Integer elimination and rational nonnegative combinations verify 422830 types. The projection exhibits competition between two different completions and also shows that the counting relaxation still allows zero.

## 1   Why retain both cubic counts?

Study 610 reduced the census through order thirteen to seven coordinates. The P interval alone had no holes. Retaining A exposed a congruence at its upper end. The issue here is whether B, the other cubic type, carries independent information.

A pattern G at order fourteen arises by extending either cubic type. In one expansion it occurs once, in another twice. These two capacities together with a third one from the Petersen deficit bind A and B to a narrow interval near an extremum.

The system remains finite and linear. Aggregation by isomorphism type loses the identity of the common neighbour chosen by each embedding. Attainment means that a nonnegative integral table exists. Every deduction about an actual host uses only necessity.

## 2   Model, coordinates and labels

The host is a simple undirected graph on 3250 vertices of degree 57. Adjacent pairs have no common neighbour and nonadjacent distinct pairs have exactly one. Every induced subgraph avoids triangles and quadrangles. N(X) counts induced injections of a labelled X. Divide by the automorphism order for the unlabelled count.

Adjoin a vertex to a parent Y with exact old neighbourhood S, writing Y[S] for the result. Old neighbours must be pairwise at distance at least three in Y, including infinite distance. For an admissible prescription R of size at most two the following sum includes R itself.

    sum_{admissible S containing R} N(Y[S]) = w(R) N(Y)
    w(empty)=3250-|Y|,   w({v})=57-deg_Y(v),   w(pair)=1

Count unused vertices, unused neighbours or the unique common neighbour, respectively. For an admissible pair this neighbour lies outside the parent. Isomorphic children from different masks occur with multiplicity. Normalize the empty graph to one and require every count nonnegative and divisible by its own group order.

The atlas has new indices. P, A, B, C, D and E are the same patterns as in Study 610. The table lists indices and labelling factors. F from Study 610 is always set to zero in our lift. We specify that pattern by adjacency masks here.

    pattern    P    A    B    C    D    E    G    H    I
    row       23    0    3    1   82   48    5   28   33
    factor   120   18   16   18    4   16    2    4    2
    F masks   4144 7168 4416 4736 2561 1281 1156
              2120 548 280 98 146 15

## 3   Projection theorem

Write T=266266000 and K=3240T. Introduce two deficits W and U, and use V and Y for the counts scaled by eight. Remainders are least nonnegative representatives throughout.

    W = 60(T-P)      U = K-9A      V = 8B      Y = 8E

Theorem 1. Nonnegative integral P, A, B and E extend to a compatible table through order fourteen precisely when P is at most T and the six conditions below hold.

    U >= 3(W mod 9)                             (1)
    V + 2Y <= K-W                               (2)
    2V <= 2K-3W                                 (3)
    2(W-V) <= U                                 (4)
    V-W <= U                                    (5)
    2(V+Y+2W-K) <= 9A                           (6)

The factor three in (1) is essential. At thirteen the residue imposes only a single loss. At fourteen a different extension charges it three times. The slopes in (4) and (5) also differ. A symmetric absolute-value replacement would enlarge the region.

## 4   Extracting constraints from the atlas

Use N followed by an index for a labelled count. Divide the identities in rows 2, 6, 8, 29, 34 and 36 by positive factors to obtain the following conditions on unlabelled coordinates.

    C <= A      G <= V      2G <= 9A
    4H <= W     9C+I <= W   G+I <= W

Row 49 gives (2). Rows 60, 66, 71, 74 and 81 give the next five inequalities. Some nonnegative higher-order counts on the left have been dropped. The resulting tests are weaker, which is sufficient for necessity.

    3W <= U+27C
    2W <= U+2G
    V+Y+2W <= K+G
    W+V <= U+2G
    V+3W <= K+G+2H+I

Rows 83, 85 and 91 also give I at most 2D, 2I at most W, and 2D at most U. We keep these tests for the lift. Every omitted coordinate will be set to zero in that construction. Its effect on all other patterns is checked separately.

For example, row 8 takes row 7 and subtracts row 5 twice to give 18A-4G. Treating the two isomorphic completions as one unlabelled event would give only 9A at least G and lose the factor two in (6).

## 5   Eliminating three order-fourteen counts

Nonnegativity of G and I forces W nonnegative. Since 9C is at most W, C is bounded by the floor of W/9. Thus U is at least 3W minus 27 times that floor, proving (1).

In row 81, G+I is at most W and 2H is at most W/2. Applying both caps gives V at most K-3W/2. Separate estimates on G and I would spend part of the capacity twice.

Apply G at most V in row 66 for (4), G at most W in row 74 for (5), and 2G at most 9A in row 71 for (6). Only part of the nonnegativity information in the first 92 atlas entries was needed.

## 6   The first step of the lift

First maximize G subject to its three immediate caps, independently of C, D and I. Let H use its full capacity. Since W is a multiple of sixty, H is integral.

    G = min(W,V,floor(9A/2))       H = W/4

Three lower bounds must hold simultaneously. For G=W use nonnegative U, (5) and (2). For G=V use (4) and nonnegative U for the first two. For the third use Y at most K/2 and 2W at most 120T.

If the third term is strictly smallest then W is positive, hence at least sixty. Now U+2G is at least K-1 and 2W is at most 120T. By (3), W+V is at most K-W/2, again at most K-1. The remaining lower bound after rounding is (6). Ties with the first two terms were covered by their cases.

## 7   Completing the lift

Allocate a positive C only when row 60 requires compensation. Let I absorb the residual demand of row 81. Choosing D=I avoids a second parity split.

    C = 0 if 3W <= U, otherwise floor(W/9)
    I = max(0,V+5W/2-K-G)       D = I
    F = 0      Z11 = ... = Z30 = 0

If 3W exceeds U, then A exceeds (K-3W)/9, which dominates W/9. Hence C is at most A. Row 60 follows from (1). Row 71 and (3) give I at most W/2 and G+I at most W, respectively.

If I is positive, G cannot be W by (3). Nor can G be V, since 5W/2 is smaller than K. Thus G is the floor of 9A/2 and is strictly below W. This forces 9A at most 2W, U at least 3W and C zero. Positive I and positive C therefore never compete for the same capacity in this lift.

The following five supplementary bounds hold as well. When I is zero, the three involving U follow from rows 66, 60 and 66, using nonnegative U in the last step. For positive I use U at least 3W and 2I at most W.

    2W + 2D <= U+2G+I      W + 2D <= U+9C+I
    W + 2D <= U+G+I        D <= 60T       F <= 0

## 8   Why the remaining types admit the lift

A further step is essential. Once the thirty coordinates are chosen, every other pattern must simultaneously have a nonnegative integral count with automorphism divisibility. Checking just the fifteen selected directions of Section 4 would leave this open.

Process increasing orders and decreasing edge counts at each order. At any vertex of degree at most two, delete it, prescribe its exact neighbourhood and subtract all strict supersets. A type of minimum degree at least three contributes a new coordinate. There are twenty-three such types at order fourteen and seven up to order thirteen.

Each row now has a constant and thirty slopes. Every admissible extension equation is checked coefficient by coefficient, with zero residual. The 31 integers in each row are divisible by its automorphism order. After division by those orders, each level sums to its total number of vertex subsets with all slopes cancelling.

Set Z11 through Z30 to zero. The ten surviving slots, ordered P then A through I, are nonnegative with the following componentwise caps times T. In each row multiply positive slopes by zero, negative slopes by the caps and add the constant. A nonnegative result certifies the row.

    (1,360,405,7,60,203,0,60,15,30)

A total of 1854 rows require finer checks. Divide by positive common factors and express constants in units of T. Exactly 775 directions remain. The certificate expresses each as a nonnegative rational combination of 31 quantities, namely T, ten coordinates, fifteen slacks from Section 4 and five supplementary slacks from Section 7. Every component is checked with integral numerators and denominators.

For example, row 6 requires G at most 8B. The box permits B zero and G at 60T, so the test misses this row. The corresponding slack alone suffices. Other directions can use several slacks and all coefficients are in dual.json. This finishes the reverse implication of Theorem 1.

## 9   Four lower bounds in global counts

Theorem 2. Every candidate host satisfies the next inequalities. Divide the right sides by the positive coefficients on the left and take ceilings. The maximum of the four answers and zero is a lower bound.

     60P >= 8B + 16E - 3180T
     90P >= 8B - 3150T
    120P >= 9A - 16B - 3120T
    240P >= 16B + 16E - 9A - 6240T

Substitute W and U into (2), (3), (4) and (6). Conversely (5) gives 9A+8B+60P at most 3300T. A large A accompanied by a large B can therefore constrain P from above.

The second line forces positivity once B exceeds 104842237500. By the third, when B is zero it suffices that 9A exceed 3120T. By the fourth, if A vanishes it suffices that 8B+8E exceed 3120T. The observations required by these tests differ.

## 10   A residue modulo six at the boundary

If A=360T then U=0. Condition (1) forces nine to divide W. Conditions (4) and (5) force V=W, so eight also divides W. As W=60(T-P), both three and two divide T-P. Thus P is congruent to T, which is four modulo six.

Taking P=4, A=95855760000, B=1996994970 and E=0 meets every condition. Four is the best bound on this face of the counting model. This contrasts with the equality point at P=1 in the order-thirteen model.

More generally, for fixed P the minimum loss from 360T is zero if P is four modulo six, two if P is a multiple of three, and one otherwise.

Proof. If three divides P then W is six modulo nine and (1) gives U at least eighteen. Other nonequality cases lose at least one. Conversely take B the floor of W/8 and E zero. As the residue of W modulo eight is zero or four, 2(W-V) is at most eight. Together with the respective residues modulo nine this verifies all six tests.

## 11   The zero slice and attainability

If A is at least 360T-s, U is at most 9s. Conditions (4) and (5) give asymmetric allowances.

    W - floor(9s/2) <= 8B <= W + 9s

At P=0 and maximum A we have s=2 and W divisible by eight. The multiples of eight in the interval are W-8, W, W+8 and W+16. With E zero each passes all six tests. Thus B ranges exactly from 1996994999 to 1996995002.

For P alone set A, B and E to zero. To maximize B for a fixed P, take A=W/6, E zero and B the floor of (3150T+90P)/8. Condition (6) uses 9A=3W/2 here. With B required to vanish, the maximum A is the floor of (3120T+120P)/9, again with E zero.

## 12   What observations can exclude zero?

Theorem 3. Assume that A, B and E are compatible for some P. Zero is feasible exactly when A is at most 95855759998 and none of the four numerators in Section 9 is positive.

Necessity was proved above. For sufficiency the four numerators handle (2), (3), (4) and (6). Reducing the original P to zero increases W, making (5) weaker. Condition (1) is exactly the integral cap on A. The compatibility assumption ensures the original (5).

A concrete remaining target is to use overlap data in a host to exclude the entire region for A, B and E at zero. Rearranging the equations of Section 2 alone cannot achieve that, since the reverse construction still works at zero.

## 13   Reproduction and proof scope

Columns give order, types, parent-mask pairs, rows vanishing with all thirty coordinates zero, rows involving P and rows missed by the box. Select old vertices recursively in increasing order subject to distance at least three. Every mask has a unique increasing order. Every nonempty diagram has a deletion leading back to the preceding level, proving coverage by induction.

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
    12   12066     230446      10    9000      2
    13   58933    1130396      47   52078     74
    14  347498    6580876     338  332667   1778

Lean derives necessity from 92 diagram relations and signs, and checks the 31 supporting inequalities of the lift, the residue test, envelopes and zero criterion. Diagram identification, enumeration, divisibility and the 775 combinations are verified computationally outside the kernel.

Reproduce with Lean 4.19.0, Python 3.12 and pynauty 2.8.8.1. Extract and run sh replay.sh. Masks and isomorphisms are in witness.json, multipliers in dual.json.

## 14   References and atlas key

K. Kovacikova, Induced Subgraphs in Strongly Regular Graphs, arXiv:1812.05353, treats order ten. Z. Zhang, Study 610 in this series, treats order thirteen. B. D. McKay and A. Piperno, Practical graph isomorphism, II, Journal of Symbolic Computation 60 (2014), 94-112.

Rows 0 through 91 prove necessity. Rows 92 through 107 supply the remaining bases of order fourteen. The m values are adjacency masks starting at label zero. Delete red u, compact labels in order and read the required set R in those labels. The images in the parent are pi. Plus signs list strict supersets and their target rows, to be subtracted separately.

### N00    /    Order 12     Edges 18     Aut 18

    m  14 1089 2177 769 2624 1408 146 100 2088 1048 546 276
    N0 = 18A
    Base pattern
    N / Aut = A

### N01    /    Order 13     Edges 21     Aut 18

    m  1030 4225 2305 1184 1344 4168 2096 2058 4116 7168 537 708 802
    N1 = 18C
    Base pattern
    N / Aut = C

### N02    /    Order 13     Edges 20     Aut 6

    m  6144 176 1296 592 14 2114 4136 5122 4612 2312 2180 1569 449
    N2 = 1 N0 - N1
         = 18A - 18C
    u = 0     H = N0
    R = {10, 11}
    pi = 1,2,3,0,10,9,6,11,8,7,5,4
    + 3080  ->  N1
    N / Aut = 3A - 3C

### N03    /    Order 12     Edges 18     Aut 16

    m  14 2113 641 1281 3200 2816 386 84 104 1060 536 50
    N3 = 16B
    Base pattern
    N / Aut = B

### N04    /    Order 13     Edges 20     Aut 4

    m  6144 548 1090 1168 776 2178 4356 4136 2128 4114 2060 1313 705
    N4 = 1 N3
         = 16B
    u = 0     H = N3
    R = {10, 11}
    pi = 0,2,5,11,3,7,8,4,1,9,10,6
    No extra masks
    N / Aut = 4B

### N05    /    Order 14     Edges 23     Aut 2

    m  1284 2568 8201 4102 3200 10304 5152 12304 6145 9218 593 306 456 676
    N5 = 2G
    Base pattern
    N / Aut = G

### N06    /    Order 14     Edges 22     Aut 1

    m  2050 12289 10496 2688 7168 9728 1408 8264 4164 4136 112 29 786 166
    N6 = 1 N4 - N5
         = 16B - 2G
    u = 0     H = N4
    R = {0, 10}
    pi = 0,7,4,10,6,1,9,5,8,2,3,11,12
    + 1057  ->  N5
    N / Aut = 16B - 2G

### N07    /    Order 13     Edges 20     Aut 2

    m  6144 112 648 1284 1538 4226 2306 2084 4168 4116 2072 1217 801
    N7 = 1 N0
         = 18A
    u = 0     H = N0
    R = {10, 11}
    pi = 1,11,8,0,6,10,4,5,2,3,9,7
    No extra masks
    N / Aut = 9A

### N08    /    Order 14     Edges 22     Aut 2

    m  2050 12289 2432 10752 7168 704 1312 8228 4164 4136 8272 29 786 1162
    N8 = 1 N7 - N5 - N5
         = 18A - 4G
    u = 0     H = N7
    R = {0, 10}
    pi = 0,4,5,6,2,3,9,10,7,8,1,11,12
    + 1041  ->  N5
    + 1057  ->  N5
    N / Aut = 9A - 2G

### N09    /    Order 0     Edges 0     Aut 1

    m  -
    N9 = 1
    Normalization
    N / Aut = 1

### N10    /    Order 1     Edges 0     Aut 1

    m  0
    N10 = 3250 N9
         = 3250
    u = 0     H = N9
    R = {}
    pi = 
    No extra masks
    N / Aut = 3250

### N11    /    Order 2     Edges 1     Aut 2

    m  2 1
    N11 = 57 N10
         = 185250
    u = 0     H = N10
    R = {0}
    pi = 0
    No extra masks
    N / Aut = 92625

### N12    /    Order 2     Edges 0     Aut 2

    m  0 0
    N12 = 3249 N10 - N11
         = 10374000
    u = 0     H = N10
    R = {}
    pi = 0
    + 1  ->  N11
    N / Aut = 5187000

### N13    /    Order 3     Edges 2     Aut 2

    m  4 4 3
    N13 = 1 N12
         = 10374000
    u = 2     H = N12
    R = {0, 1}
    pi = 0,1
    No extra masks
    N / Aut = 5187000

### N14    /    Order 3     Edges 1     Aut 2

    m  0 4 2
    N14 = 57 N12 - N13
         = 580944000
    u = 1     H = N12
    R = {1}
    pi = 0,1
    + 3  ->  N13
    N / Aut = 290472000

### N15    /    Order 3     Edges 0     Aut 6

    m  0 0 0
    N15 = 3248 N12 - N14 - N13 - N14
         = 32522490000
    u = 0     H = N12
    R = {}
    pi = 0,1
    + 1  ->  N14
    + 2  ->  N14
    + 3  ->  N13
    N / Aut = 5420415000

### N16    /    Order 4     Edges 3     Aut 6

    m  8 8 8 7
    N16 = 55 N13
         = 570570000
    u = 0     H = N13
    R = {2}
    pi = 0,1,2
    No extra masks
    N / Aut = 95095000

### N17    /    Order 4     Edges 2     Aut 2

    m  0 8 8 6
    N17 = 1 N15 - N16
         = 31951920000
    u = 3     H = N15
    R = {1, 2}
    pi = 0,1,2
    + 7  ->  N16
    N / Aut = 15975960000

### N18    /    Order 5     Edges 4     Aut 2

    m  8 16 24 5 6
    N18 = 1 N17
         = 31951920000
    u = 3     H = N17
    R = {0, 2}
    pi = 0,1,2,3
    No extra masks
    N / Aut = 15975960000

### N19    /    Order 6     Edges 6     Aut 12

    m  6 17 33 48 10 12
    N19 = 1 N18
         = 31951920000
    u = 0     H = N18
    R = {0, 1}
    pi = 0,1,2,3,4
    No extra masks
    N / Aut = 2662660000

### N20    /    Order 7     Edges 8     Aut 4

    m  34 65 72 36 96 25 22
    N20 = 1 N19
         = 31951920000
    u = 4     H = N19
    R = {4, 5}
    pi = 0,1,3,5,2,4
    No extra masks
    N / Aut = 7987980000

### N21    /    Order 8     Edges 10     Aut 8

    m  48 80 160 192 131 69 42 28
    N21 = 1 N20
         = 31951920000
    u = 0     H = N20
    R = {3, 4}
    pi = 0,2,4,1,3,5,6
    No extra masks
    N / Aut = 3993990000

### N22    /    Order 9     Edges 12     Aut 12

    m  24 288 192 161 321 74 52 268 146
    N22 = 1 N21
         = 31951920000
    u = 0     H = N21
    R = {2, 3}
    pi = 0,3,1,2,4,7,6,5
    No extra masks
    N / Aut = 2662660000

### N23    /    Order 10     Edges 15     Aut 120

    m  14 49 577 385 322 642 148 104 536 292
    N23 = 120P
    Base pattern
    N / Aut = P

### N24    /    Order 10     Edges 14     Aut 8

    m  576 384 208 352 772 648 13 38 26 49
    N24 = 1 N22 - N23
         = 31951920000 - 120P
    u = 0     H = N22
    R = {5, 8}
    pi = 2,3,4,5,8,0,7,6,1
    + 289  ->  N23
    N / Aut = 3993990000 - 15P

### N25    /    Order 11     Edges 16     Aut 8

    m  6 1153 769 416 704 1544 1296 26 76 52 98
    N25 = 1 N24
         = 31951920000 - 120P
    u = 0     H = N24
    R = {0, 1}
    pi = 0,1,2,3,4,5,6,7,8,9
    No extra masks
    N / Aut = 3993990000 - 15P

### N26    /    Order 12     Edges 18     Aut 2

    m  2560 3072 2208 2368 608 276 152 1092 1064 1041 898 15
    N26 = 1 N25
         = 31951920000 - 120P
    u = 1     H = N25
    R = {9, 10}
    pi = 0,7,10,8,3,6,4,5,2,9,1
    No extra masks
    N / Aut = 15975960000 - 60P

### N27    /    Order 13     Edges 20     Aut 4

    m  2560 4352 1104 1184 2180 2120 4132 4120 3074 5121 780 305 706
    N27 = 1 N26
         = 31951920000 - 120P
    u = 0     H = N26
    R = {8, 10}
    pi = 0,7,8,6,5,2,3,9,1,10,4,11
    No extra masks
    N / Aut = 7987980000 - 30P

### N28    /    Order 14     Edges 23     Aut 4

    m  4116 8232 1089 2562 2305 1154 10244 6176 9232 5128 804 216 8833 4418
    N28 = 4H
    Base pattern
    N / Aut = H

### N29    /    Order 14     Edges 22     Aut 4

    m  6 5121 8705 2208 2368 4360 4240 8264 8240 6148 10242 1560 610 1412
    N29 = 1 N27 - N28 - N28
         = 31951920000 - 120P - 8H
    u = 0     H = N27
    R = {0, 1}
    pi = 0,1,2,3,4,5,6,7,8,9,10,11,12
    + 7  ->  N28
    + 11  ->  N28
    N / Aut = 7987980000 - 30P - 2H

### N30    /    Order 11     Edges 16     Aut 4

    m  1536 1280 1104 1184 292 536 644 328 146 97 15
    N30 = 1 N24
         = 31951920000 - 120P
    u = 0     H = N24
    R = {8, 9}
    pi = 0,2,3,4,8,7,5,9,1,6
    No extra masks
    N / Aut = 7987980000 - 30P

### N31    /    Order 12     Edges 18     Aut 2

    m  2304 1536 3104 2128 1160 196 296 560 1089 2178 278 525
    N31 = 1 N30
         = 31951920000 - 120P
    u = 0     H = N30
    R = {7, 10}
    pi = 1,2,5,3,6,9,7,0,8,10,4
    No extra masks
    N / Aut = 15975960000 - 60P

### N32    /    Order 13     Edges 20     Aut 2

    m  4352 2560 7168 1072 4168 2184 2320 4640 1089 1154 780 102 149
    N32 = 1 N31 - N1
         = 31951920000 - 120P - 18C
    u = 0     H = N31
    R = {7, 11}
    pi = 0,2,4,7,3,9,6,1,8,10,11,5
    + 2177  ->  N1
    N / Aut = 15975960000 - 60P - 9C

### N33    /    Order 14     Edges 23     Aut 2

    m  8198 2081 1089 1184 2368 4106 4116 10248 9232 7168 780 658 8800 4481
    N33 = 2I
    Base pattern
    N / Aut = I

### N34    /    Order 14     Edges 22     Aut 2

    m  6 8705 5121 14336 2144 8336 4368 4640 9280 2178 2308 1560 204 298
    N34 = 1 N32 - N33
         = 31951920000 - 120P - 18C - 2I
    u = 0     H = N32
    R = {0, 1}
    pi = 0,1,2,3,4,5,6,7,8,9,10,11,12
    + 11  ->  N33
    N / Aut = 15975960000 - 60P - 9C - I

### N35    /    Order 13     Edges 20     Aut 1

    m  4608 2304 4192 6160 1096 3076 148 2624 5122 1153 816 170 269
    N35 = 1 N31
         = 31951920000 - 120P
    u = 0     H = N31
    R = {8, 11}
    pi = 0,5,3,4,2,7,9,8,1,10,11,6
    No extra masks
    N / Aut = 31951920000 - 120P

### N36    /    Order 14     Edges 22     Aut 1

    m  6 9217 4609 8384 12320 2192 6152 296 5248 10244 2306 1632 340 538
    N36 = 1 N35 - N33 - N5
         = 31951920000 - 120P - 2G - 2I
    u = 0     H = N35
    R = {0, 1}
    pi = 0,1,2,3,4,5,6,7,8,9,10,11,12
    + 19  ->  N33
    + 67  ->  N5
    N / Aut = 31951920000 - 120P - 2G - 2I

### N37    /    Order 4     Edges 1     Aut 4

    m  0 0 8 4
    N37 = 57 N15 - N17 - N16 - N17
         = 1789307520000
    u = 2     H = N15
    R = {2}
    pi = 0,1,2
    + 5  ->  N17
    + 6  ->  N17
    + 7  ->  N16
    N / Aut = 447326880000

### N38    /    Order 5     Edges 4     Aut 2

    m  16 16 8 20 11
    N38 = 1 N17
         = 31951920000
    u = 3     H = N17
    R = {2, 3}
    pi = 1,2,0,3
    No extra masks
    N / Aut = 15975960000

### N39    /    Order 5     Edges 3     Aut 2

    m  0 8 16 18 12
    N39 = 1 N37 - N38
         = 1757355600000
    u = 3     H = N37
    R = {1, 3}
    pi = 0,1,2,3
    + 11  ->  N38
    N / Aut = 878677800000

### N40    /    Order 6     Edges 6     Aut 2

    m  32 40 48 18 12 7
    N40 = 1 N18
         = 31951920000
    u = 1     H = N18
    R = {2, 4}
    pi = 1,2,0,3,4
    No extra masks
    N / Aut = 15975960000

### N41    /    Order 6     Edges 5     Aut 10

    m  0 12 18 34 36 24
    N41 = 1 N39 - N40
         = 1725403680000
    u = 1     H = N39
    R = {1, 2}
    pi = 0,1,2,3,4
    + 7  ->  N40
    N / Aut = 172540368000

### N42    /    Order 7     Edges 7     Aut 2

    m  2 65 80 96 36 24 14
    N42 = 1 N41
         = 1725403680000
    u = 1     H = N41
    R = {0, 5}
    pi = 0,1,5,2,4,3
    No extra masks
    N / Aut = 862701840000

### N43    /    Order 8     Edges 9     Aut 4

    m  20 40 65 130 129 66 164 88
    N43 = 1 N42
         = 1725403680000
    u = 2     H = N42
    R = {0, 5}
    pi = 0,4,2,1,5,3,6
    No extra masks
    N / Aut = 431350920000

### N44    /    Order 9     Edges 11     Aut 2

    m  36 72 129 258 96 273 146 324 168
    N44 = 1 N43
         = 1725403680000
    u = 4     H = N43
    R = {4, 5}
    pi = 0,1,2,3,4,5,6,7
    No extra masks
    N / Aut = 862701840000

### N45    /    Order 10     Edges 13     Aut 8

    m  192 320 640 768 608 400 19 37 42 28
    N45 = 1 N44 - N24
         = 1693451760000 + 120P
    u = 0     H = N44
    R = {5, 6}
    pi = 0,1,4,7,8,2,3,5,6
    + 100  ->  N24
    N / Aut = 211681470000 + 15P

### N46    /    Order 11     Edges 15     Aut 4

    m  640 1280 96 400 1544 1156 772 41 74 81 50
    N46 = 1 N45
         = 1693451760000 + 120P
    u = 2     H = N45
    R = {4, 5}
    pi = 0,3,4,5,1,2,6,9,7,8
    No extra masks
    N / Aut = 423362940000 + 30P

### N47    /    Order 12     Edges 17     Aut 8

    m  1280 2560 152 100 772 2312 1544 3076 49 82 193 162
    N47 = 1 N46 - N3
         = 1693451760000 + 120P - 16B
    u = 0     H = N46
    R = {7, 9}
    pi = 2,3,4,7,9,10,8,0,5,1,6
    + 641  ->  N3
    N / Aut = 211681470000 + 15P - 2B

### N48    /    Order 13     Edges 20     Aut 16

    m  4144 5376 6656 4288 769 3073 2312 1544 82 148 162 100 15
    N48 = 16E
    Base pattern
    N / Aut = E

### N49    /    Order 13     Edges 19     Aut 8

    m  6 2561 5121 304 200 1544 4624 3088 6152 98 164 386 324
    N49 = 1 N47 - N48 - N48
         = 1693451760000 + 120P - 16B - 32E
    u = 0     H = N47
    R = {0, 1}
    pi = 0,1,2,3,4,5,6,7,8,9,10,11
    + 7  ->  N48
    + 11  ->  N48
    N / Aut = 211681470000 + 15P - 2B - 4E

### N50    /    Order 8     Edges 9     Aut 1

    m  32 160 144 192 68 67 56 14
    N50 = 1 N42
         = 1725403680000
    u = 1     H = N42
    R = {4, 6}
    pi = 0,5,2,3,1,6,4
    No extra masks
    N / Aut = 1725403680000

### N51    /    Order 9     Edges 11     Aut 2

    m  16 160 320 384 97 274 148 74 44
    N51 = 1 N50
         = 1725403680000
    u = 1     H = N50
    R = {4, 6}
    pi = 0,3,2,5,1,6,4,7
    No extra masks
    N / Aut = 862701840000

### N52    /    Order 10     Edges 13     Aut 2

    m  544 576 264 132 896 193 290 56 84 19
    N52 = 1 N51 - N24
         = 1693451760000 + 120P
    u = 2     H = N51
    R = {2, 7}
    pi = 2,3,0,5,6,7,4,1,8
    + 133  ->  N24
    N / Aut = 846725880000 + 60P

### N53    /    Order 11     Edges 15     Aut 2

    m  1280 1536 272 544 1156 1096 416 592 69 138 51
    N53 = 1 N52
         = 1693451760000 + 120P
    u = 0     H = N52
    R = {7, 9}
    pi = 0,3,1,7,6,8,4,2,9,5
    No extra masks
    N / Aut = 846725880000 + 60P

### N54    /    Order 12     Edges 17     Aut 1

    m  2560 640 320 1056 1408 2312 3076 2066 52 1027 600 225
    N54 = 1 N53
         = 1693451760000 + 120P
    u = 3     H = N53
    R = {4, 9}
    pi = 1,3,2,6,0,4,5,8,9,7,10
    No extra masks
    N / Aut = 1693451760000 + 120P

### N55    /    Order 13     Edges 20     Aut 2

    m  6 4609 3073 6208 4256 2320 392 592 1120 2178 4356 556 1050
    N55 = 1 N31 - N1
         = 31951920000 - 120P - 18C
    u = 0     H = N31
    R = {0, 1}
    pi = 0,1,2,3,4,5,6,7,8,9,10,11
    + 35  ->  N1
    N / Aut = 15975960000 - 60P - 9C

### N56    /    Order 13     Edges 19     Aut 2

    m  1056 320 640 5376 3584 6145 4226 2116 2058 4116 25 432 616
    N56 = 1 N54 - N55
         = 1661499840000 + 240P + 18C
    u = 1     H = N54
    R = {5, 7}
    pi = 2,1,5,4,6,0,9,3,7,8,10,11
    + 161  ->  N55
    N / Aut = 830749920000 + 120P + 9C

### N57    /    Order 14     Edges 22     Aut 2

    m  2054 1537 25 164 324 8264 4144 4616 9232 8322 4354 12289 3264 2848
    N57 = 2Z21
    Base pattern
    N / Aut = Z21

### N58    /    Order 14     Edges 22     Aut 2

    m  2050 12289 10368 6400 3584 8768 5152 4612 9224 176 336 29 202 294
    N58 = 1 N2
         = 18A - 18C
    u = 0     H = N2
    R = {0, 10}
    pi = 0,7,5,4,8,9,10,6,2,3,1,11,12
    No extra masks
    N / Aut = 9A - 9C

### N59    /    Order 14     Edges 22     Aut 2

    m  2050 13 8706 5122 8352 4368 2432 592 1120 4228 8456 12353 2600 3092
    N59 = 1 N55
         = 31951920000 - 120P - 18C
    u = 0     H = N55
    R = {0, 10}
    pi = 0,1,2,4,5,6,7,8,9,10,3,11,12
    No extra masks
    N / Aut = 15975960000 - 60P - 9C

### N60    /    Order 14     Edges 21     Aut 2

    m  3072 768 9280 5248 8480 4624 4356 8712 82 162 13 12289 2152 2196
    N60 = 1 N56 - N57 - N58 - N59
         = 1629547920000 + 360P - 18A + 54C - 2Z21
    u = 1     H = N56
    R = {7, 8}
    pi = 0,3,4,6,7,8,9,1,2,10,5,11,12
    + 385  ->  N57
    + 896  ->  N58
    + 1408  ->  N59
    N / Aut = 814773960000 + 180P - 9A + 27C - Z21

### N61    /    Order 10     Edges 13     Aut 4

    m  8 576 384 49 328 648 146 100 532 290
    N61 = 1 N51 - N24
         = 1693451760000 + 120P
    u = 1     H = N51
    R = {5, 8}
    pi = 0,3,4,5,6,1,7,8,2
    + 289  ->  N24
    N / Aut = 423362940000 + 30P

### N62    /    Order 11     Edges 15     Aut 4

    m  384 1028 514 656 1288 1216 800 41 81 76 50
    N62 = 1 N61 - N25
         = 1661499840000 + 240P
    u = 1     H = N61
    R = {1, 9}
    pi = 2,0,4,6,9,5,8,7,3,1
    + 515  ->  N25
    N / Aut = 415374960000 + 60P

### N63    /    Order 12     Edges 17     Aut 1

    m  2112 96 1040 3200 2308 2562 131 328 656 1312 524 57
    N63 = 1 N62
         = 1661499840000 + 240P
    u = 0     H = N62
    R = {5, 10}
    pi = 1,0,3,8,10,2,9,6,5,7,4
    No extra masks
    N / Aut = 1661499840000 + 240P

### N64    /    Order 13     Edges 19     Aut 2

    m  4608 3072 384 4256 2240 2568 5136 28 6148 1057 578 306 329
    N64 = 1 N63
         = 1661499840000 + 240P
    u = 0     H = N63
    R = {8, 11}
    pi = 0,2,9,3,5,7,10,4,1,6,11,8
    No extra masks
    N / Aut = 830749920000 + 120P

### N65    /    Order 14     Edges 22     Aut 2

    m  2054 385 1537 560 1096 4232 8464 8226 4162 8204 4116 12289 3360 2752
    N65 = 2Z15
    Base pattern
    N / Aut = Z15

### N66    /    Order 14     Edges 21     Aut 2

    m  2304 1536 4176 8352 548 1048 8452 4360 193 8210 4130 12289 3204 2632
    N66 = 1 N64 - N65 - N8
         = 1661499840000 + 240P - 18A + 4G - 2Z15
    u = 1     H = N64
    R = {8, 9}
    pi = 2,5,6,9,10,3,4,7,0,1,8,11,12
    + 769  ->  N65
    + 896  ->  N8
    N / Aut = 830749920000 + 120P - 9A + 2G - Z15

### N67    /    Order 12     Edges 17     Aut 2

    m  2112 520 1040 2178 2308 3584 385 1096 592 290 164 57
    N67 = 1 N46
         = 1693451760000 + 120P
    u = 0     H = N46
    R = {5, 10}
    pi = 0,1,7,8,4,2,5,6,9,10,3
    No extra masks
    N / Aut = 846725880000 + 60P

### N68    /    Order 12     Edges 18     Aut 2

    m  2064 3584 2208 2368 97 532 1048 1284 648 290 194 15
    N68 = 1 N25
         = 31951920000 - 120P
    u = 0     H = N25
    R = {3, 10}
    pi = 3,10,9,0,1,2,6,4,7,8,5
    No extra masks
    N / Aut = 15975960000 - 60P

### N69    /    Order 13     Edges 20     Aut 1

    m  2050 4129 5632 4416 6272 194 1064 560 2568 388 2116 1297 30
    N69 = 1 N68
         = 31951920000 - 120P
    u = 0     H = N68
    R = {0, 10}
    pi = 0,1,2,3,4,5,6,7,10,9,8,11
    No extra masks
    N / Aut = 31951920000 - 120P

### N70    /    Order 13     Edges 19     Aut 2

    m  2080 1040 6400 5632 4226 4161 416 592 1092 2184 266 517 60
    N70 = 1 N67 - N48 - N69
         = 1661499840000 + 240P - 16E
    u = 0     H = N67
    R = {4, 10}
    pi = 2,3,5,4,0,6,8,7,9,10,1,11
    + 1041  ->  N48
    + 1552  ->  N69
    N / Aut = 830749920000 + 120P - 8E

### N71    /    Order 14     Edges 21     Aut 1

    m  9216 12288 768 10304 8352 2576 4616 4368 2180 100 6145 1320 1218 27
    N71 = 1 N70 - N6
         = 1661499840000 + 240P - 16B - 16E + 2G
    u = 1     H = N70
    R = {11, 12}
    pi = 0,1,2,9,3,8,7,4,10,5,12,6,11
    + 6146  ->  N6
    N / Aut = 1661499840000 + 240P - 16B - 16E + 2G

### N72    /    Order 12     Edges 17     Aut 2

    m  2304 1536 536 1060 324 392 3088 2592 49 134 74 193
    N72 = 1 N46 - N3
         = 1693451760000 + 120P - 16B
    u = 0     H = N46
    R = {7, 10}
    pi = 1,3,4,7,9,5,6,0,8,10,2
    + 1153  ->  N3
    N / Aut = 846725880000 + 60P - 8B

### N73    /    Order 13     Edges 19     Aut 1

    m  5120 6144 768 4256 4672 1096 304 2312 196 2068 2081 1666 27
    N73 = 1 N72
         = 1693451760000 + 120P - 16B
    u = 1     H = N72
    R = {10, 11}
    pi = 1,0,2,7,3,5,4,8,11,10,6,9
    No extra masks
    N / Aut = 1693451760000 + 120P - 16B

### N74    /    Order 14     Edges 21     Aut 1

    m  9216 4608 384 12304 2184 8512 4256 84 2084 10242 6145 1808 1098 553
    N74 = 1 N73 - N8
         = 1693451760000 + 120P - 18A - 16B + 4G
    u = 1     H = N73
    R = {8, 11}
    pi = 0,2,3,7,4,6,8,9,1,10,11,5,12
    + 2306  ->  N8
    N / Aut = 1693451760000 + 120P - 18A - 16B + 4G

### N75    /    Order 13     Edges 19     Aut 1

    m  4608 1088 384 5376 4256 3088 6146 532 2060 2177 42 864 89
    N75 = 1 N63
         = 1661499840000 + 240P
    u = 0     H = N63
    R = {8, 11}
    pi = 2,1,9,7,3,4,6,5,0,10,11,8
    No extra masks
    N / Aut = 1661499840000 + 240P

### N76    /    Order 14     Edges 22     Aut 1

    m  2054 529 1281 208 42 4368 9224 4616 8228 8322 4164 12289 3232 2880
    N76 = Z18
    Base pattern
    N / Aut = Z18

### N77    /    Order 13     Edges 20     Aut 1

    m  4608 3072 2568 84 4360 5184 168 2368 1168 1029 802 4230 2097
    N77 = 1 N68
         = 31951920000 - 120P
    u = 1     H = N68
    R = {9, 10}
    pi = 0,5,9,1,3,8,7,10,4,6,2,11
    No extra masks
    N / Aut = 31951920000 - 120P

### N78    /    Order 14     Edges 22     Aut 1

    m  6 9217 6145 5136 168 8720 10368 336 4736 2336 2058 1604 8460 4194
    N78 = 1 N77 - N28 - N33
         = 31951920000 - 120P - 4H - 2I
    u = 0     H = N77
    R = {0, 1}
    pi = 0,1,2,3,4,5,6,7,8,9,10,11,12
    + 11  ->  N28
    + 67  ->  N33
    N / Aut = 31951920000 - 120P - 4H - 2I

### N79    /    Order 13     Edges 20     Aut 2

    m  6144 168 336 530 1036 2114 4132 5122 2564 4360 2192 1313 705
    N79 = 1 N3
         = 16B
    u = 0     H = N3
    R = {10, 11}
    pi = 1,9,0,2,11,5,6,10,3,7,4,8
    No extra masks
    N / Aut = 8B

### N80    /    Order 14     Edges 22     Aut 1

    m  2050 12289 10752 3328 6272 9280 800 8464 200 4164 4136 29 1554 166
    N80 = 1 N79 - N5
         = 16B - 2G
    u = 0     H = N79
    R = {0, 10}
    pi = 0,6,4,8,7,1,9,3,5,10,2,11,12
    + 1057  ->  N5
    N / Aut = 16B - 2G

### N81    /    Order 14     Edges 21     Aut 1

    m  2560 1280 8352 9232 6152 2116 4640 5124 12290 8257 138 49 464 780
    N81 = 1 N75 - N76 - N78 - N80
         = 1629547920000 + 360P - 16B + 2G + 4H + 2I - Z18
    u = 0     H = N75
    R = {8, 10}
    pi = 1,4,3,8,7,9,5,6,0,10,2,11,12
    + 1281  ->  N76
    + 1344  ->  N78
    + 1792  ->  N80
    N / Aut = 1629547920000 + 360P - 16B + 2G + 4H + 2I - Z18

### N82    /    Order 13     Edges 20     Aut 4

    m  4144 4864 6208 5248 2305 1537 1284 2568 82 162 104 148 15
    N82 = 4D
    Base pattern
    N / Aut = D

### N83    /    Order 14     Edges 22     Aut 2

    m  6144 8576 8288 12800 11264 644 1284 4130 2114 2088 4176 785 1161 30
    N83 = 1 N82 - N33
         = 4D - 2I
    u = 0     H = N82
    R = {10, 11}
    pi = 0,1,2,3,8,9,4,5,6,7,10,11,12
    + 3074  ->  N33
    N / Aut = 2D - I

### N84    /    Order 13     Edges 20     Aut 2

    m  4352 2560 5136 3104 100 152 2320 4640 1089 1154 780 4170 2181
    N84 = 1 N31
         = 31951920000 - 120P
    u = 0     H = N31
    R = {7, 11}
    pi = 0,4,2,7,5,9,6,1,8,10,11,3
    No extra masks
    N / Aut = 15975960000 - 60P

### N85    /    Order 14     Edges 22     Aut 2

    m  6 8705 5121 10272 6208 200 304 4640 9280 2178 2308 1560 8340 4362
    N85 = 1 N84 - N33 - N33
         = 31951920000 - 120P - 4I
    u = 0     H = N84
    R = {0, 1}
    pi = 0,1,2,3,4,5,6,7,8,9,10,11,12
    + 19  ->  N33
    + 35  ->  N33
    N / Aut = 15975960000 - 60P - 2I

### N86    /    Order 10     Edges 13     Aut 2

    m  384 640 320 544 224 280 532 19 37 74
    N86 = 1 N44
         = 1725403680000
    u = 0     H = N44
    R = {6, 7}
    pi = 0,3,4,7,6,8,2,1,5
    No extra masks
    N / Aut = 862701840000

### N87    /    Order 11     Edges 15     Aut 2

    m  384 1056 576 1168 776 642 1284 41 81 52 74
    N87 = 1 N86
         = 1725403680000
    u = 1     H = N86
    R = {4, 9}
    pi = 2,1,5,4,0,9,8,6,7,3
    No extra masks
    N / Aut = 862701840000

### N88    /    Order 12     Edges 17     Aut 2

    m  2304 1536 56 2116 1156 772 1288 2576 97 162 82 137
    N88 = 1 N87 - N0
         = 1725403680000 - 18A
    u = 0     H = N87
    R = {7, 10}
    pi = 2,3,7,4,10,5,8,1,6,9,0
    + 1153  ->  N0
    N / Aut = 862701840000 - 9A

### N89    /    Order 13     Edges 19     Aut 2

    m  6 4609 3073 112 4232 2312 1544 2576 5152 194 324 164 274
    N89 = 1 N88 - N82
         = 1725403680000 - 18A - 4D
    u = 0     H = N88
    R = {0, 1}
    pi = 0,1,2,3,4,5,6,7,8,9,10,11
    + 7  ->  N82
    N / Aut = 862701840000 - 9A - 2D

### N90    /    Order 14     Edges 22     Aut 2

    m  2054 641 1281 1552 104 8336 4368 4130 8260 8202 4108 12289 3264 2848
    N90 = 2Z19
    Base pattern
    N / Aut = Z19

### N91    /    Order 14     Edges 21     Aut 1

    m  8208 12544 8736 8384 97 4116 2072 1288 642 2308 6272 1600 1058 15
    N91 = 1 N89 - N90
         = 1725403680000 - 18A - 4D - 2Z19
    u = 0     H = N89
    R = {3, 12}
    pi = 4,9,11,0,1,2,5,3,6,8,10,12,7
    + 4616  ->  N90
    N / Aut = 1725403680000 - 18A - 4D - 2Z19

### N92    /    Order 14     Edges 22     Aut 8

    m  82 2305 552 1156 4129 8212 8705 10248 9218 4164 4360 4226 3600 480
    N92 = 8Z11
    Base pattern
    N / Aut = Z11

### N93    /    Order 14     Edges 22     Aut 8

    m  82 2305 648 1060 4129 8216 8705 10244 9218 4164 4360 4226 3600 480
    N93 = 8Z12
    Base pattern
    N / Aut = Z12

### N94    /    Order 14     Edges 22     Aut 12

    m  336 608 2568 1284 2177 1154 4099 8240 8201 8198 4136 4116 11328 4992
    N94 = 12Z13
    Base pattern
    N / Aut = Z13

### N95    /    Order 14     Edges 22     Aut 4

    m  608 336 2184 1284 2562 1153 4099 8228 8202 8209 4136 4116 11328 4992
    N95 = 4Z14
    Base pattern
    N / Aut = Z14

### N96    /    Order 14     Edges 22     Aut 2

    m  2054 521 1041 162 324 4168 8240 9224 4624 8450 4228 12289 3360 2752
    N96 = 2Z16
    Base pattern
    N / Aut = Z16

### N97    /    Order 14     Edges 22     Aut 2

    m  2054 521 1041 322 164 8464 8328 4176 4136 9218 4612 12289 3456 2656
    N97 = 2Z17
    Base pattern
    N / Aut = Z17

### N98    /    Order 14     Edges 22     Aut 2

    m  2054 1153 769 560 1096 4232 8464 8226 4164 8204 4114 12289 3360 2752
    N98 = 2Z20
    Base pattern
    N / Aut = Z20

### N99    /    Order 14     Edges 21     Aut 336

    m  14 769 5121 10241 3328 12544 9728 6656 50 194 84 152 164 104
    N99 = 336Z22
    Base pattern
    N / Aut = Z22

### N100    /    Order 14     Edges 21     Aut 14

    m  14 769 9217 6145 8736 4368 5248 10304 1058 2066 324 648 104 148
    N100 = 14Z23
    Base pattern
    N / Aut = Z23

### N101    /    Order 14     Edges 21     Aut 12

    m  14 769 10241 5121 4416 8832 9232 6176 2066 1058 584 388 152 100
    N101 = 12Z24
    Base pattern
    N / Aut = Z24

### N102    /    Order 14     Edges 21     Aut 8

    m  14 1281 10241 4609 2368 1664 8336 4192 530 296 8226 4116 2184 1092
    N102 = 8Z25
    Base pattern
    N / Aut = Z25

### N103    /    Order 14     Edges 21     Aut 8

    m  14 1537 10241 4353 13312 3328 8832 6208 552 322 50 164 152 84
    N103 = 8Z26
    Base pattern
    N / Aut = Z26

### N104    /    Order 14     Edges 21     Aut 4

    m  14 2305 8705 5121 10304 6272 4624 9248 1538 324 392 50 104 148
    N104 = 4Z27
    Base pattern
    N / Aut = Z27

### N105    /    Order 14     Edges 21     Aut 4

    m  14 2561 5121 8449 14336 9344 4736 2144 1544 322 292 146 84 56
    N105 = 4Z28
    Base pattern
    N / Aut = Z28

### N106    /    Order 14     Edges 21     Aut 4

    m  14 8705 5121 2305 12416 10304 672 1104 1544 322 388 4136 2068 50
    N106 = 4Z29
    Base pattern
    N / Aut = Z29

### N107    /    Order 14     Edges 21     Aut 2

    m  14 8705 6145 1281 13312 10368 896 4192 2120 1090 536 292 148 50
    N107 = 2Z30
    Base pattern
    N / Aut = Z30


