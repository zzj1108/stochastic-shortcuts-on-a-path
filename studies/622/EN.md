# Quartic spectral classification for uniform signed hexagons

Zijia Zhang · 2026-12-28 · Working paper. Research, writing and formalization assisted by ChatGPT.

Let X be a simple graph with parameters (3250,57,0,1). Give its edges arbitrary signs and multiply along a cycle to define its sign. Suppose the excess of positive over negative hexagons through a two-edge path is independent of the path. Then every hexagon is positive and switching at selected vertices makes the edge signs constant.

Study 621 excluded equal counts. Here we classify all possible constants. The proof first restricts a quartic using traces and rational factor degrees for a real symmetric matrix, then uses four small primes to exclude the remaining integral candidates.

## 1   From two-edge paths to a quartic

Write S for the signed adjacency matrix. The unique shortest path of a nonedge belongs to 3080 hexagons. Label the two neighbourhoods away from the common point by their matching. Two distinct indices specify the complementary four steps. Write u for the common excess.

The nonreversing four-step matrix F of Study 621 equals u times the square of S at nonedges and has zero diagonal. The following matrix is consequently supported on edges and commutes with S.

    F-u(S^2-57I) = S^4-(169+u)S^2+(3192+57u)I

Commutation equates the ratio to S on incident edges. Connectivity gives a constant h. This ratio counts the signed excess of pentagons through an edge, since the square of S vanishes there. Choosing another neighbour on each side determines a unique centre, giving 3136 pentagons.

Negating every edge makes h nonnegative without changing u. Thus S is annihilated by the following integral polynomial with both parameters even.

    f(x)=x^4-(169+u)x^2-hx+3192+57u
    -3080 <= u <= 3080          0 <= h <= 3136

## 2   The first four traces

The traces from powers zero through three are 3250, zero, 185250 and zero. Integrality of the characteristic polynomial gives equal multiplicities to roots of each rational irreducible factor that occurs. A missing factor is assigned multiplicity zero. This convention allows roots of f that are not eigenvalues.

We separate zero h from positive h. In the first case two possible eigenvalues of the square suffice. In the second the key restriction is that f must have two distinct integer roots, even though it need not be the minimal polynomial.

## 3   Excluding the even polynomial

Suppose h vanishes. The square of S is nonscalar as each nonedge entry is plus or minus one. It therefore has exactly two eigenvalues straddling the mean 57. If irrational quadratic conjugates, they have equal multiplicity and sum to 114. But 169+u is odd. Both must be integers.

Write the roots as 57-d and 57+e. Evaluation of the quadratic at 57 gives de=3192. Positive semidefiniteness gives d at most 57. The multiplicity of the larger root follows from the mean.

    m = 3250d/(d+e) = 3250d^2/(3192+d^2)

Appendix A checks d from one through 57. Every divisor of 3192 in this range gives a nonintegral multiplicity, excluding zero h.

## 4   Why two integer roots are required

Irreducibility of f over the rationals would make the order divisible by four. With two irreducible quadratics the two pair sums are opposites. If zero the product is even. Otherwise trace zero forces equal multiplicities, again making the order a multiple of four. A repeated quadratic must have zero root sum.

For a linear times an irreducible cubic, let r be the linear root. The cubic has root sum minus r. Nonzero r again gives divisibility of the order by four. For zero r each nonzero eigenvalue satisfies x cubed equal to (169+u)x+h. Summation and the vanishing first and third traces force h zero since some eigenvalue is nonzero.

Finally with one irreducible quadratic and a repeated linear root r the quadratic root sum is minus twice r. Nonzero r forces total multiplicity at r twice that of each quadratic conjugate, again impossible. Zero r removes the linear coefficient. A fully split polynomial with just one distinct root is impossible as well. Monicity makes every rational root integral.

## 5   A bound covering unused roots

The spectral radius alone cannot bound a root unused by the spectrum. For real x of absolute value y greater than 57 the coefficient bounds directly give

    f(x) >= (y-57)((y+57)y^2-3136) > 0

It suffices to examine the 6555 distinct pairs among 115 integers in the closed interval.

## 6   Eliminating both unknowns

Take roots r less than s. Write w for the fixed part. Two linear equations in u,h give

    w(x) = x^4-169x^2+3192
    z = (r-s)(57+rs)
    z u = s w(r)-r w(s)
    z h = (57-s^2)w(r)-(57-r^2)w(s)

When z vanishes the first numerator is nonzero for each corresponding pair, checked in the kernel. Otherwise divisibility, range and parity leave 54 root pairs representing 49 distinct parameter pairs.

## 7   Trace tests at several primes

Write t(j) for the power traces. Iterate the recurrence of f and check for each prime p

    t(p) = 0    t(2p) = 185250    t(3p) = 0    mod p

This applies the rotation of index words from Study 621 to S, its square and its cube. For primes 7,11,17,23 in this order the survival counts are

    initial     7       11       17       23
       54      33       16       10        6

The final six pairs come from a single polynomial with roots minus 56, minus eight, seven and 57. These are roots of the quartic. The positive adjacency matrix does not require minus 56 in its spectrum.

## 8   Recovering the signing

The sole pair is u=3080 and h=3136. Every pentagon is positive. Root the graph and take its first and second layer tree edges. Switch successively outwards to make the tree positive. Each nontree edge joins second-layer points in distinct branches and completes a pentagon with four tree edges, so is positive too. Undo the possible initial global negation for the classification.

Conversely a vertex switch contributes paired factors around cycles and global negation preserves every hexagon sign. Thus constancy is equivalent to switching to a constant signing.

## 9   Returning to branch and cell counts

Revision 2. Sections 1 through 8 treat arbitrary undirected signs and are independent of the transport error in the first version of Study 621. We withdraw the conversion in the original Section 9 from one alternating transport to a negative hexagon. A single triple supplies only six directed values.

Under all odd concurrent transports, the revised Study 623 uses pentagon parity and local cuts to exclude a uniform even-cell count. Applying the undirected classification to other transports requires a proof that opposite directions agree after a suitable transformation. This does not follow merely from odd branch transports.

## 10   Verification

Lean 4.19.0 checks the even-case divisibility, two multiplicity contradictions and the full sieve over 6555 pairs. The text supplies the real spectral reduction, rotation argument and graph interpretation. Appendix B gives trace differences. Appendix C separately multiplies four-dimensional remainder vectors, avoiding dependence on one recurrence implementation.

## A   Even polynomial

First test divisibility by d, then divide the numerator by the denominator shown.

     d   rem   denom    numerator   rem    quo
     1     0    3193      3250      57      1
     2     0    3196     13000     216      4
     3     0    3201     29250     441      9
     4     0    3208     52000     672     16
     5     2    3217     81250     825     25
     6     0    3228    117000     792     36
     7     0    3241    159250     441     49
     8     0    3256    208000    2872     63
     9     6    3273    263250    1410     80
    10     2    3292    325000    2384     98
    11     2    3313    393250    2316    118
    12     0    3336    468000     960    140
    13     7    3361    549250    1407    163
    14     0    3388    637000      56    188
    15    12    3417    731250      12    214
    16     8    3448    832000    1032    241
    17    13    3481    939250    2861    269
    18     6    3516   1053000    1716    299
    19     0    3553   1173250     760    330
    20    12    3592   1300000    3288    361
    21     0    3633   1433250    1848    394
    22     2    3676   1573000    3348    427
    23    18    3721   1719250     148    462
    24     0    3768   1872000    3072    496
    25    17    3817   2031250     606    532
    26    20    3868   2197000    3844    567
    27     6    3921   2369250     966    604
    28     0    3976   2548000    3360    640
    29     2    4033   2733250    2909    677
    30    12    4092   2925000    3312    714
    31    30    4153   3123250     194    752
    32    24    4216   3328000    1576    789
    33    24    4281   3539250    3144    826
    34    30    4348   3757000     328    864
    35     7    4417   3981250    1533    901
    36    24    4488   4212000    2256    938
    37    10    4561   4449250    2275    975
    38     0    4636   4693000    1368   1012
    39    33    4713   4943250    4026   1048
    40    32    4792   5200000     680   1085
    41    35    4873   5463250     617   1121
    42     0    4956   5733000    3864   1156
    43    10    5041   6009250     378   1192
    44    24    5128   6292000    5072   1226
    45    42    5217   6581250    2613   1261
    46    18    5308   6877000    3140   1295
    47    43    5401   7179250    1321   1329
    48    24    5496   7488000    2448   1362
    49     7    5593   7803250    1015   1395
    50    42    5692   8125000    2516   1427
    51    30    5793   8453250    1263   1459
    52    20    5896   8788000    2960   1490
    53    12    6001   9129250    1729   1521
    54     6    6108   9477000    3492   1551
    55     2    6217   9831250    2173   1581
    56     0    6328   10192000    3920   1610
    57     0    6441   10559250    2451   1639

## B   Trace differences    p = 7

A star marks passage of all three congruences for this prime alone. Retain all candidates to allow alternative test orders.

        r    s      u      h        p   2p   3p
    * -56   -8   3080   3136         0    0    0
    * -56    7   3080   3136         0    0    0
    * -56   57   3080   3136         0    0    0
    * -27    6    700   2184         0    0    0
      -23   -9    496   1760         6    6    0
    * -22    6    428   1232         0    0    0
    * -19    6    284    728         0    0    0
      -18   19    220    296         6    1    2
    * -13    5     74    392         0    0    0
    * -12   -9     88    672         0    0    0
      -11    3    -34     40         2    4    6
      -11   19    164   1192         6    1    2
      -10    0    -56    130         2    6    2
    * -10   15     44    560         0    0    0
       -9   -7    -14    400         4    1    4
       -9    0    -56    288         4    1    4
    *  -9    6    844   2688         0    0    0
       -9   10   -116    128         6    1    2
    *  -8   -6    -40    406         0    0    0
    *  -8    0    -56    392         0    0    0
    *  -8    7   3080   3136         0    0    0
    *  -8    9   -248    224         0    0    0
    *  -8   19    200    616         0    0    0
    *  -8   45   1864   2072         0    0    0
    *  -8   57   3080   3136         0    0    0
    *  -7    0    -56    448         0    0    0
    *  -7    6    140    224         0    0    0
    *  -6   -3    -68    504         0    0    0
    *  -6    0    -56    462         0    0    0
    *  -6   10   -796   3052         0    0    0
    *  -6   12    -80    546         0    0    0
    *  -6   13     -4    280         0    0    0
       -5    0    -56    440         3    1    3
       -5    2    -36    312         1    6    0
    *  -5   12   -136    952         0    0    0
       -4    0    -56    388         5    6    5
    *  -4   13   -264   2520         0    0    0
       -3    0    -56    312         2    6    2
       -3   14   -196   2552         2    6    2
       -2    0    -56    218         4    1    4
    *  -2    1    -52    112         0    0    0
       -2   12    -64    430         6    6    0
    *  -1    0    -56    112         0    0    0
        0   11    -56     88         2    6    2
        0   12    -56    372         4    1    4
    *   0   13    -56    728         0    0    0
    *   0   14    -56   1162         0    0    0
    *   0   15    -56   1680         0    0    0
        0   16    -56   2288         3    1    3
        0   17    -56   2992         5    6    5
    *   2   19     60   2856         0    0    0
        3   21    154   3048         5    6    5
        5   19    174   1032         6    6    0
    *   7   57   3080   3136         0    0    0

## B   Trace differences    p = 11

A star marks passage of all three congruences for this prime alone. Retain all candidates to allow alternative test orders.

        r    s      u      h        p   2p   3p
    * -56   -8   3080   3136         0    0    0
    * -56    7   3080   3136         0    0    0
    * -56   57   3080   3136         0    0    0
      -27    6    700   2184         8    8    6
    * -23   -9    496   1760         0    0    0
    * -22    6    428   1232         0    0    0
      -19    6    284    728         2    4    7
    * -18   19    220    296         0    0    0
    * -13    5     74    392         0    0    0
    * -12   -9     88    672         0    0    0
      -11    3    -34     40         1    8    3
      -11   19    164   1192        10    8    8
      -10    0    -56    130         4    8    1
    * -10   15     44    560         0    0    0
    *  -9   -7    -14    400         0    0    0
       -9    0    -56    288         7    8   10
    *  -9    6    844   2688         0    0    0
       -9   10   -116    128         8   10    8
       -8   -6    -40    406         5    4    5
       -8    0    -56    392         1    8    3
    *  -8    7   3080   3136         0    0    0
       -8    9   -248    224         3   10    3
    *  -8   19    200    616         0    0    0
       -8   45   1864   2072         3   10    3
    *  -8   57   3080   3136         0    0    0
       -7    0    -56    448        10    4    8
    *  -7    6    140    224         0    0    0
       -6   -3    -68    504         9    4    4
    *  -6    0    -56    462         0    0    0
       -6   10   -796   3052         3    8    5
    *  -6   12    -80    546         0    0    0
       -6   13     -4    280         3    8    5
    *  -5    0    -56    440         0    0    0
    *  -5    2    -36    312         0    0    0
       -5   12   -136    952         8    8    6
       -4    0    -56    388         1    4    3
    *  -4   13   -264   2520         0    0    0
       -3    0    -56    312        10    8    8
    *  -3   14   -196   2552         0    0    0
       -2    0    -56    218         4    8    1
       -2    1    -52    112         2    2   10
       -2   12    -64    430         2    2    8
       -1    0    -56    112         7    8   10
    *   0   11    -56     88         0    0    0
        0   12    -56    372         4    8    1
        0   13    -56    728         7    8   10
        0   14    -56   1162         1    8    3
        0   15    -56   1680        10    4    8
    *   0   16    -56   2288         0    0    0
    *   0   17    -56   2992         0    0    0
        2   19     60   2856         8   10    8
    *   3   21    154   3048         0    0    0
        5   19    174   1032         9    4    4
    *   7   57   3080   3136         0    0    0

## B   Trace differences    p = 17

A star marks passage of all three congruences for this prime alone. Retain all candidates to allow alternative test orders.

        r    s      u      h        p   2p   3p
    * -56   -8   3080   3136         0    0    0
    * -56    7   3080   3136         0    0    0
    * -56   57   3080   3136         0    0    0
    * -27    6    700   2184         0    0    0
    * -23   -9    496   1760         0    0    0
    * -22    6    428   1232         0    0    0
    * -19    6    284    728         0    0    0
    * -18   19    220    296         0    0    0
      -13    5     74    392         1    8    8
    * -12   -9     88    672         0    0    0
      -11    3    -34     40         4   15    0
    * -11   19    164   1192         0    0    0
      -10    0    -56    130         4    5   10
      -10   15     44    560        15   10   10
    *  -9   -7    -14    400         0    0    0
       -9    0    -56    288        13   15    7
    *  -9    6    844   2688         0    0    0
    *  -9   10   -116    128         0    0    0
    *  -8   -6    -40    406         0    0    0
       -8    0    -56    392         4   15   10
    *  -8    7   3080   3136         0    0    0
       -8    9   -248    224        13    3   16
       -8   19    200    616         7    8    6
    *  -8   45   1864   2072         0    0    0
    *  -8   57   3080   3136         0    0    0
       -7    0    -56    448        13    5    7
       -7    6    140    224        11   11   13
       -6   -3    -68    504        13   15    0
    *  -6    0    -56    462         0    0    0
    *  -6   10   -796   3052         0    0    0
       -6   12    -80    546        16    6    0
       -6   13     -4    280         5   16   10
       -5    0    -56    440         8    6    3
       -5    2    -36    312        15   11    9
       -5   12   -136    952         0    6    0
    *  -4    0    -56    388         0    0    0
       -4   13   -264   2520        14    7    9
       -3    0    -56    312        13    5    7
       -3   14   -196   2552        13    6    2
    *  -2    0    -56    218         0    0    0
    *  -2    1    -52    112         0    0    0
    *  -2   12    -64    430         0    0    0
       -1    0    -56    112        11   11    2
    *   0   11    -56     88         0    0    0
        0   12    -56    372         8    6    3
    *   0   13    -56    728         0    0    0
        0   14    -56   1162        13    5    7
    *   0   15    -56   1680         0    0    0
        0   16    -56   2288        11   11    2
    *   0   17    -56   2992         0    0    0
        2   19     60   2856         0   11    0
        3   21    154   3048         6    9    4
    *   5   19    174   1032         0    0    0
    *   7   57   3080   3136         0    0    0

## B   Trace differences    p = 23

A star marks passage of all three congruences for this prime alone. Retain all candidates to allow alternative test orders.

        r    s      u      h        p   2p   3p
    * -56   -8   3080   3136         0    0    0
    * -56    7   3080   3136         0    0    0
    * -56   57   3080   3136         0    0    0
    * -27    6    700   2184         0    0    0
    * -23   -9    496   1760         0    0    0
      -22    6    428   1232         7   20   12
      -19    6    284    728        19   17    1
    * -18   19    220    296         0    0    0
      -13    5     74    392        11   19    3
      -12   -9     88    672        17   12   18
    * -11    3    -34     40         0    0    0
    * -11   19    164   1192         0    0    0
      -10    0    -56    130        12    5   22
    * -10   15     44    560         0    0    0
    *  -9   -7    -14    400         0    0    0
    *  -9    0    -56    288         0    0    0
       -9    6    844   2688        15   22   10
       -9   10   -116    128        14    9   11
       -8   -6    -40    406        14   12   17
       -8    0    -56    392        13   12   20
    *  -8    7   3080   3136         0    0    0
       -8    9   -248    224        11   12   18
       -8   19    200    616        19   21    6
    *  -8   45   1864   2072         0    0    0
    *  -8   57   3080   3136         0    0    0
    *  -7    0    -56    448         0    0    0
       -7    6    140    224        11   11   16
    *  -6   -3    -68    504         0    0    0
       -6    0    -56    462        15   21   16
       -6   10   -796   3052         9   10    4
    *  -6   12    -80    546         0    0    0
       -6   13     -4    280        10   22   19
    *  -5    0    -56    440         0    0    0
       -5    2    -36    312        18    8    6
       -5   12   -136    952        13    1   17
    *  -4    0    -56    388         0    0    0
       -4   13   -264   2520        19   13   13
       -3    0    -56    312        11   10    1
       -3   14   -196   2552        17   20    0
    *  -2    0    -56    218         0    0    0
       -2    1    -52    112        22   22    0
    *  -2   12    -64    430         0    0    0
    *  -1    0    -56    112         0    0    0
        0   11    -56     88         4    2   15
        0   12    -56    372        19    2    8
        0   13    -56    728        12    5   22
    *   0   14    -56   1162         0    0    0
        0   15    -56   1680        13   12   20
    *   0   16    -56   2288         0    0    0
        0   17    -56   2992        15   21   16
        2   19     60   2856        12    1    7
        3   21    154   3048         4   19    3
    *   5   19    174   1032         0    0    0
    *   7   57   3080   3136         0    0    0

## C   Remainders    p = 7

Each block runs from constant through cubic. The powers are p, 2p and 3p.

       r     s      first        second      third
     -56    -8      0  0  0  1  0  0  1  0  0  0  0  1
     -56     7      0  0  0  1  0  0  1  0  0  0  0  1
     -56    57      0  0  0  1  0  0  1  0  0  0  0  1
     -27     6      0  0  0  1  0  0  1  0  0  0  0  1
     -23    -9      3  2  0  1  6  3  5  2  4  5  3  0
     -22     6      0  5  0  3  1  0  0  0  0  5  0  3
     -19     6      0  1  0  0  0  0  1  0  0  0  0  1
     -18    19      1  6  2  6  6  2  6  1  5  4  3  3
     -13     5      0  1  0  0  0  0  1  0  0  0  0  1
     -12    -9      0  1  0  0  0  0  1  0  0  0  0  1
     -11     3      2  2  6  3  1  1  2  6  2  4  1  3
     -11    19      1  6  2  6  6  2  6  1  5  4  3  3
     -10     0      0  2  1  1  0  3  4  3  0  1  1  2
     -10    15      0  1  0  0  0  0  1  0  0  0  0  1
      -9    -7      0  1  2  1  0  0  5  2  0  0  2  2
      -9     0      0  1  2  1  0  0  5  2  0  0  2  2
      -9     6      0  1  0  0  0  0  1  0  0  0  0  1
      -9    10      1  6  2  6  6  2  6  1  5  4  3  3
      -8    -6      0  1  0  0  0  0  1  0  0  0  0  1
      -8     0      0  0  0  1  0  0  1  0  0  0  0  1
      -8     7      0  0  0  1  0  0  1  0  0  0  0  1
      -8     9      0  1  0  0  0  0  1  0  0  0  0  1
      -8    19      0  1  0  0  0  0  1  0  0  0  0  1
      -8    45      0  1  0  0  0  0  1  0  0  0  0  1
      -8    57      0  0  0  1  0  0  1  0  0  0  0  1
      -7     0      0  0  0  1  0  0  1  0  0  0  0  1
      -7     6      0  0  0  1  0  0  1  0  0  0  0  1
      -6    -3      0  1  0  0  0  0  1  0  0  0  0  1
      -6     0      0  0  0  1  0  0  1  0  0  0  0  1
      -6    10      0  1  0  0  0  0  1  0  0  0  0  1
      -6    12      0  1  0  0  0  0  1  0  0  0  0  1
      -6    13      0  2  0  6  0  0  1  0  0  3  0  5
      -5     0      0  1  5  1  0  0  5  5  0  0  5  2
      -5     2      4  2  0  1  6  4  5  5  3  5  4  0
      -5    12      0  1  0  0  0  0  1  0  0  0  0  1
      -4     0      0  2  6  1  0  4  4  4  0  1  6  2
      -4    13      0  1  0  0  0  0  1  0  0  0  0  1
      -3     0      0  2  1  1  0  3  4  3  0  1  1  2
      -3    14      0  2  1  1  0  3  4  3  0  1  1  2
      -2     0      0  1  2  1  0  0  5  2  0  0  2  2
      -2     1      0  1  0  0  0  0  1  0  0  0  0  1
      -2    12      3  2  0  1  6  3  5  2  4  5  3  0
      -1     0      0  0  0  1  0  0  1  0  0  0  0  1
       0    11      0  2  1  1  0  3  4  3  0  1  1  2
       0    12      0  1  2  1  0  0  5  2  0  0  2  2
       0    13      0  0  0  1  0  0  1  0  0  0  0  1
       0    14      0  0  0  1  0  0  1  0  0  0  0  1
       0    15      0  0  0  1  0  0  1  0  0  0  0  1
       0    16      0  1  5  1  0  0  5  5  0  0  5  2
       0    17      0  2  6  1  0  4  4  4  0  1  6  2
       2    19      0  1  0  0  0  0  1  0  0  0  0  1
       3    21      0  2  6  1  0  4  4  4  0  1  6  2
       5    19      3  2  0  1  6  3  5  2  4  5  3  0
       7    57      0  0  0  1  0  0  1  0  0  0  0  1

## C   Remainders    p = 11

Each block runs from constant through cubic. The powers are p, 2p and 3p.

       r     s      first        second      third
     -56    -8      0  1  0  0  0  0  1  0  0  0  0  1
     -56     7      0  1  0  0  0  0  1  0  0  0  0  1
     -56    57      0  1  0  0  0  0  1  0  0  0  0  1
     -27     6      3 10  7  3  3  9  8  3  5  4  8  6
     -23    -9      0  1  0  0  0  0  1  0  0  0  0  1
     -22     6      0  0  0  4  0  0  1  0  0  0  0  1
     -19     6      9  5 10  2  7  8 10  4  4  3  2  8
     -18    19      0  1  0  0  0  0  1  0  0  0  0  1
     -13     5      0  1  0  0  0  0  1  0  0  0  0  1
     -12    -9      0  1  0  0  0  0  1  0  0  0  0  1
     -11     3      0  3 10  5  0  5  4  7  0  6  8  5
     -11    19      0  3  1  5  0  6  4  4  0  6  3  5
     -10     0      0  9  7  7  0  5  4  3  0  2 10  0
     -10    15      0  1  0  0  0  0  1  0  0  0  0  1
      -9    -7      0  1  0  0  0  0  1  0  0  0  0  1
      -9     0      0  9  4  7  0  6  4  8  0  2  1  0
      -9     6      0  1  0  0  0  0  1  0  0  0  0  1
      -9    10      7  5  5  8  6  5 10 10  7  4  5  9
      -8    -6      4  8  4  1  1 10  2  3  4  7  4  2
      -8     0      0  3 10  5  0  5  4  7  0  6  8  5
      -8     7      0  1  0  0  0  0  1  0  0  0  0  1
      -8     9      4  5  6  8  6  6 10  1  4  4  6  9
      -8    19      0  5  0  2  0  0  1  0  0 10  0  6
      -8    45      4  5  6  8  6  6 10  1  4  4  6  9
      -8    57      0  1  0  0  0  0  1  0  0  0  0  1
      -7     0      0  1  1  8  0  0  8  1  0  0  3  3
      -7     6      0  1  0  0  0  0  1  0  0  0  0  1
      -6    -3      2  5  1  2  7  3 10  7  7  3  9  8
      -6     0      0  0  0  4  0  0  1  0  0  0  0  1
      -6    10      8 10  4  3  3  2  8  8  6  4  3  6
      -6    12      0  1  0  0  0  0  1  0  0  0  0  1
      -6    13      8 10  4  3  3  2  8  8  6  4  3  6
      -5     0      0  0  0  4  0  0  1  0  0  0  0  1
      -5     2      0  1  0  0  0  0  1  0  0  0  0  1
      -5    12      3 10  7  3  3  9  8  3  5  4  8  6
      -4     0      0  1 10  8  0  0  8 10  0  0  8  3
      -4    13      0  1  0  0  0  0  1  0  0  0  0  1
      -3     0      0  3  1  5  0  6  4  4  0  6  3  5
      -3    14      0  5  0  2  0  0  1  0  0 10  0  6
      -2     0      0  9  7  7  0  5  4  3  0  2 10  0
      -2     1      5  8  1  9  5  7  2  9  3  2  5  2
      -2    12      7  7  0  9  7  6  1  9  6  2  0  4
      -1     0      0  9  4  7  0  6  4  8  0  2  1  0
       0    11      0  0  0  4  0  0  1  0  0  0  0  1
       0    12      0  9  7  7  0  5  4  3  0  2 10  0
       0    13      0  9  4  7  0  6  4  8  0  2  1  0
       0    14      0  3 10  5  0  5  4  7  0  6  8  5
       0    15      0  1  1  8  0  0  8  1  0  0  3  3
       0    16      0  0  0  4  0  0  1  0  0  0  0  1
       0    17      0  0  0  4  0  0  1  0  0  0  0  1
       2    19      7  5  5  8  6  5 10 10  7  4  5  9
       3    21      0  1  0  0  0  0  1  0  0  0  0  1
       5    19      2  5  1  2  7  3 10  7  7  3  9  8
       7    57      0  1  0  0  0  0  1  0  0  0  0  1

## C   Remainders    p = 17

Each block runs from constant through cubic. The powers are p, 2p and 3p.

       r     s      first        second      third
     -56    -8      0  1  0  0  0  0  1  0  0  0  0  1
     -56     7      0  1  0  0  0  0  1  0  0  0  0  1
     -56    57      0  1  0  0  0  0  1  0  0  0  0  1
     -27     6      0  1  0  0  0  0  1  0  0  0  0  1
     -23    -9      0  1  0  0  0  0  1  0  0  0  0  1
     -22     6      0  1  0  0  0  0  1  0  0  0  0  1
     -19     6      0  1  0  0  0  0  1  0  0  0  0  1
     -18    19      0  1  0  0  0  0  1  0  0  0  0  1
     -13     5     12 12 16 10 11  3 10 12 11  3  9 13
     -12    -9      0  1  0  0  0  0  1  0  0  0  0  1
     -11     3     16 11  7  1  9 12  6  8  0  0  0  1
     -11    19      0  1  0  0  0  0  1  0  0  0  0  1
     -10     0      0 13  4  3  0 15  6  8  0 13 10  0
     -10    15      7  0 11 13 16  5 14  3 16  5 13  4
      -9    -7      0  1  0  0  0  0  1  0  0  0  0  1
      -9     0      0 12 13 16  0 14 16  8  0  2  7  7
      -9     6      0  1  0  0  0  0  1  0  0  0  0  1
      -9    10      0  1  0  0  0  0  1  0  0  0  0  1
      -8    -6      0  1  0  0  0  0  1  0  0  0  0  1
      -8     0      0 12  4 16  0  3 16  9  0  2 10  7
      -8     7      0  1  0  0  0  0  1  0  0  0  0  1
      -8     9      7  8  9  0 14 15 13  8  3 13  7 13
      -8    19     10 13 11  3  9  4 16  1 11  3  7  6
      -8    45      0  1  0  0  0  0  1  0  0  0  0  1
      -8    57      0  1  0  0  0  0  1  0  0  0  0  1
      -7     0      0 13 13  3  0  2  6  9  0 13  7  0
      -7     6     10 10 15 12 10  9 16 12  1  6 10  9
      -6    -3      1 11 10  1  9  5  6  9  0  0  0  1
      -6     0      0  1  0  0  0  0  1  0  0  0  0  1
      -6    10      0  1  0  0  0  0  1  0  0  0  0  1
      -6    12      6  4 15 10 15 16 13  8  0  0  0  1
      -6    13      9  8 12 12  5  2  2  1  1 14  7  8
      -5     0      0 16  8  1  0  7  7  5  0 12  3 12
      -5     2      0  2 15  5  0  3 12 15  0  4  9  4
      -5    12      0 10  0  1  8  0  0  0  0 12  0  8
      -4     0      0  1  0  0  0  0  1  0  0  0  0  1
      -4    13     10  3  1  4  5  1 10  2  4 11 14  6
      -3     0      0 13 13  3  0  2  6  9  0 13  7  0
      -3    14      4  5  1 12 14  1 16  1  8 10 12 13
      -2     0      0  1  0  0  0  0  1  0  0  0  0  1
      -2     1      0  1  0  0  0  0  1  0  0  0  0  1
      -2    12      8 11 10 12  5  2  3 16  2 11 11  4
      -1     0      0 11 11  1  0 10 12  1  0  8  2 12
       0    11      0  1  0  0  0  0  1  0  0  0  0  1
       0    12      0 16  8  1  0  7  7  5  0 12  3 12
       0    13      0  1  0  0  0  0  1  0  0  0  0  1
       0    14      0 13 13  3  0  2  6  9  0 13  7  0
       0    15      0  1  0  0  0  0  1  0  0  0  0  1
       0    16      0 11 11  1  0 10 12  1  0  8  2 12
       0    17      0  0  0  3  0  0  1  0  0  0  0 16
       2    19      0 10  0  2  4  0  0  0  0  6  0  8
       3    21     11  5  7  5  8  6  3 16 13 14 16 10
       5    19      9 11  7 12  5 15  3  1 15 11  6  4
       7    57      0  1  0  0  0  0  1  0  0  0  0  1

## C   Remainders    p = 23

Each block runs from constant through cubic. The powers are p, 2p and 3p.

       r     s      first        second      third
     -56    -8      0  1  0  0  0  0  1  0  0  0  0  1
     -56     7      0  1  0  0  0  0  1  0  0  0  0  1
     -56    57      0  1  0  0  0  0  1  0  0  0  0  1
     -27     6     16 11  9 22 14  3  6  2 19  9 15  7
     -23    -9      0  1  0  0  0  0  1  0  0  0  0  1
     -22     6      1  6  0 17 16 11  1 19  5  2  0 17
     -19     6      9  1  6 21  2  0 10 20 15  0 10 13
     -18    19      0  1  0  0  0  0  1  0  0  0  0  1
     -13     5     17  6 21 10 21 17  8 11 13 16 12 10
     -12    -9     14  1 10 17 18  0  4 12  4  0 16 19
     -11     3      0  1  0  0  0  0  1  0  0  0  0  1
     -11    19     20 13 17 11  1 19  3  4 19 16 15  8
     -10     0      0 18 13 17  0  9 16  9  0 12 20 13
     -10    15      0  1  0  0  0  0  1  0  0  0  0  1
      -9    -7      0  1  0  0  0  0  1  0  0  0  0  1
      -9     0      0  1  0  0  0  0  1  0  0  0  0  1
      -9     6     10 18 19  1  7  5 12  3 22 19  5 17
      -9    10     22  1 17 17  1  0  7  6 14  0 15 16
      -8    -6      0  7 19  3  0 15 14 19  0  4  5  3
      -8     0      0 21 16  6  0 22 14  2  0  6 14 12
      -8     7      0  1  0  0  0  0  1  0  0  0  0  1
      -8     9     11 12  9 18 12 12 15  5 18 18 21 20
      -8    19     11  5 10 15 17  2  6 19 18 17  8 13
      -8    45      0  1  0  0  0  0  1  0  0  0  0  1
      -8    57      0  1  0  0  0  0  1  0  0  0  0  1
      -7     0      0  1  0  0  0  0  1  0  0  0  0  1
      -7     6      3 11 16 21  3 10 17 21 19  2 17 19
      -6    -3      0  1  0  0  0  0  1  0  0  0  0  1
      -6     0      0 19 22  7  0 16 18 19  0 10  2 10
      -6    10     15  4 11 13  9 11  3 17 22  9 10 17
      -6    12      0  1  0  0  0  0  1  0  0  0  0  1
      -6    13      4  9 15  4 18 13 11 18  3  6 17  4
      -5     0      0  1  0  0  0  0  1  0  0  0  0  1
      -5     2      5  3 18 10 15  6  9  7 17 16  6 12
      -5    12      8 11  9 16 13 22  7  3 14  6 10  6
      -4     0      0  1  0  0  0  0  1  0  0  0  0  1
      -4    13      5  9 21 21  1 20 19 18  1 20 18 19
      -3     0      0 20 10 14  0 11  8 19  0  8  3 19
      -3    14      2  6  9 17  1 14 17 20  0  0  0  1
      -2     0      0  1  0  0  0  0  1  0  0  0  0  1
      -2     1      8  9 13 17  8  8 14 17  0  0  0  1
      -2    12      0  1  0  0  0  0  1  0  0  0  0  1
      -1     0      0  1  0  0  0  0  1  0  0  0  0  1
       0    11      0  8 12 19  0 15  7 21  0  9 22  9
       0    12      0  8 11 19  0  8  7  2  0  9  1  9
       0    13      0 18 13 17  0  9 16  9  0 12 20 13
       0    14      0  1  0  0  0  0  1  0  0  0  0  1
       0    15      0 21 16  6  0 22 14  2  0  6 14 12
       0    16      0  1  0  0  0  0  1  0  0  0  0  1
       0    17      0 19 22  7  0 16 18 19  0 10  2 10
       2    19      9 14  8  6 18  3 17 12 11 21 20 16
       3    21      6 14  1 21 17 10  0  2 16  4 18 11
       5    19      0  1  0  0  0  0  1  0  0  0  0  1
       7    57      0  1  0  0  0  0  1  0  0  0  0  1

