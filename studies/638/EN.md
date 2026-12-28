# Classification of centrewise uniform even-cell counts

Zijia Zhang · 2026-12-28 · Working paper. Research, writing and formalization assisted by ChatGPT.

In a hypothetical degree-57 Moore graph of diameter two write e(uv) for the number of even transports among the 3080 separated choices at a nonedge uv. Suppose this count depends only on its unique centre. We prove it is everywhere 3080 and that neighbourhoods can be reordered to make every nonedge matching even.

There is no assumption on concurrent signs. Latin and pentagon parity first recover orientation information, after which symmetric and skew matrices require separate arguments. The signing theorem of Study 622 is used only after symmetry is established.

## 1   Start with uniform parity per centre

Let A denote adjacency. Through Section 3 use the binary field. Order neighbourhoods and let b record parity of matching along edges while fixing the common neighbour. Let D(ou) be the row sum of b at u within N(o), B equal D plus its transpose and d the global row sums of b. Define switched edge bits L.

    L(ou) = B(ou)+d(o)+d(u)

The revised Study 621 uses a Latin square of order 56 to give the first relation, where C records the parity of odd transports among 55 concurrent choices. The second follows from summing concurrent triples.

    e(uv) = C(uv)+L(ou)+L(ov) mod 2
    b(uv) = C(uv)+D(ou)+D(ov)

Suppose e has parity c(o) throughout N(o). Sum the first relation around any triple. L cancels and by the second relation the sum of C entries equals the transport bit. Thus every concurrent triple here has bit c(o). As 55 is odd, C is also constant c(o) at this root.

## 2   Pentagon parity eliminates odd roots

The first relation equates all L entries incident with a vertex. Symmetry and connectivity make L a single bit t on all edges. The 56 pentagons through an angle have identical signs under L. Switching preserves cycle products, hence the negative count under B is even.

Sections 1 through 4 of Study 623 identify that parity at nonedges with C plus AC plus CA. In entry uv of AC, remove o from the neighbours of u. The centres towards v of the remaining 56 points traverse N(v) without o by the matching. This gives its c sum omitting c(o). The reverse omits it again.

    0 = c(o)+(Ac)(u)+(Ac)(v)

Sum three such equations on any three neighbours of o. Each of the last terms occurs twice, giving zero c(o). Using only centrewise parity constancy, all concurrent transports have now been proved even.

## 3   Two kinds of real lift

Set G(ou) to minus one raised to the bit D(ou) plus d(o) on directed edges and zero elsewhere. Its transpose equals G or its negative according to the common bit t. We now pass to the reals.

    G(ou) G(uo) = (-1)^t         T = G^T G - 57I

T vanishes on the diagonal and on host edges. At a nonedge the unique intermediary gives T(uv) equal to G(ou)G(ov), precisely the matching sign. Since G is symmetric or skew, T commutes with G. The relation between directions is now proved without interpreting one alternating triple as an undirected product.

## 4   Propagation between centres

Now assume the numerical count e is constant e(o) at each centre. At uv, multiplying the entry of T squared by T(uv) sums all transport signs over common nonneighbours. The 55 concurrent terms are positive. The remaining terms are counted by e(o).

    (T^2)(uv) = l(o) T(uv)       l(o) = 2e(o)-3025

At an edge uv compare G times T squared with T squared times G. Both diagonal contributions are 3192 times G(uv). The 56 other terms on the left each equal l(u) times G(uv) since G(ux) cancels its copy inside T(xv). The same holds on the right with l(v), since reversing two factors gives no sign change.

Thus l agrees at adjacent centres, making both l and e globally constant. Even without numerical constancy this argument equates the two sums of 56 values of e at opposite ends of an edge.

## 5   Skew case

Form the matrix Q below. It is symmetric, commutes with G and is supported only on edges. At a nonedge commutation and uniqueness of o give

    Q = T^2-lT-3192I        G(uo)Q(ov) = Q(uo)G(ov)

If G is skew, the outgoing ratios Q(ou) divided by G(ou) at o are pairwise negatives. Three neighbours force all ratios zero. Hence Q vanishes.

T is nonzero with zero trace, so both positive and negative roots occur. Irrational conjugate roots would have equal multiplicities by integrality of the characteristic polynomial. Trace zero would then give zero l, contradicting oddness. Hence the roots are integers r and negative d.

    r d = 3192       1 <= d <= 57       mult(r) = 3250 d^2/(3192+d^2)

The upper bound follows from positive semidefiniteness of T plus 57I. All 57 entries in Appendix A exclude integral multiplicity. Appendix C independently starts with 3081 counts e and rejects all fourteen square discriminants.

## 6   Symmetric case and classification

Now G is symmetric. For a separated triple the three matching signs equal the two-edge products through the three centres. Because opposite directions agree, these products give the sign of the undirected hexagon. Positive hexagons at the angle number exactly e, giving constant excess twice e less 3080.

Sections 1 through 8 of Study 622 force excess 3080 and a signing switchable to a constant. Thus e equals 3080. Writing G(ou) as a constant sign times two vertex signs makes T(uv) the product of the endpoint signs. Reorder neighbourhoods accordingly to make every matching even. Conversely such orders make all triple compositions even and satisfy the premise.

## 7   Scope and limitations

This excludes centrewise uniform partitions with any count below 3080, including the value 1540 in Study 620 without assuming the proposed branch signs. Even permutations can have transpositions, so positivity of P remains open.

Lean checks local parity elimination, propagation arithmetic, skew ratios and the integer sieve. The program also checks directional signs. Latin parity, matrix commutation and the real spectral reasoning of Study 622 are written arguments.

## A   Skew divisibility

First divide 3192 by d, then check the multiplicity. Remainders never both vanish.

      d   rem denom       num  mult   rem
      1     0  3193      3250     1    57
      2     0  3196     13000     4   216
      3     0  3201     29250     9   441
      4     0  3208     52000    16   672
      5     2  3217     81250    25   825
      6     0  3228    117000    36   792
      7     0  3241    159250    49   441
      8     0  3256    208000    63  2872
      9     6  3273    263250    80  1410
     10     2  3292    325000    98  2384
     11     2  3313    393250   118  2316
     12     0  3336    468000   140   960
     13     7  3361    549250   163  1407
     14     0  3388    637000   188    56
     15    12  3417    731250   214    12
     16     8  3448    832000   241  1032
     17    13  3481    939250   269  2861
     18     6  3516   1053000   299  1716
     19     0  3553   1173250   330   760
     20    12  3592   1300000   361  3288
     21     0  3633   1433250   394  1848
     22     2  3676   1573000   427  3348
     23    18  3721   1719250   462   148
     24     0  3768   1872000   496  3072
     25    17  3817   2031250   532   606
     26    20  3868   2197000   567  3844
     27     6  3921   2369250   604   966
     28     0  3976   2548000   640  3360
     29     2  4033   2733250   677  2909
     30    12  4092   2925000   714  3312
     31    30  4153   3123250   752   194
     32    24  4216   3328000   789  1576
     33    24  4281   3539250   826  3144
     34    30  4348   3757000   864   328
     35     7  4417   3981250   901  1533
     36    24  4488   4212000   938  2256
     37    10  4561   4449250   975  2275
     38     0  4636   4693000  1012  1368
     39    33  4713   4943250  1048  4026
     40    32  4792   5200000  1085   680
     41    35  4873   5463250  1121   617
     42     0  4956   5733000  1156  3864
     43    10  5041   6009250  1192   378
     44    24  5128   6292000  1226  5072
     45    42  5217   6581250  1261  2613
     46    18  5308   6877000  1295  3140
     47    43  5401   7179250  1329  1321
     48    24  5496   7488000  1362  2448
     49     7  5593   7803250  1395  1015
     50    42  5692   8125000  1427  2516
     51    30  5793   8453250  1459  1263
     52    20  5896   8788000  1490  2960
     53    12  6001   9129250  1521  1729
     54     6  6108   9477000  1551  3492
     55     2  6217   9831250  1581  2173
     56     0  6328  10192000  1610  3920
     57     0  6441  10559250  1639  2451

## B   Orientations and products

Six outgoing signs in consecutive centre pairs. The last column reverses three directions in the skew case.

     1  2  3  4  5  6     all    pair   skew
    -1 -1 -1 -1 -1 -1      1       1     -1
    -1 -1 -1 -1 -1  1     -1      -1      1
    -1 -1 -1 -1  1 -1     -1      -1      1
    -1 -1 -1 -1  1  1      1       1     -1
    -1 -1 -1  1 -1 -1     -1      -1      1
    -1 -1 -1  1 -1  1      1       1     -1
    -1 -1 -1  1  1 -1      1       1     -1
    -1 -1 -1  1  1  1     -1      -1      1
    -1 -1  1 -1 -1 -1     -1      -1      1
    -1 -1  1 -1 -1  1      1       1     -1
    -1 -1  1 -1  1 -1      1       1     -1
    -1 -1  1 -1  1  1     -1      -1      1
    -1 -1  1  1 -1 -1      1       1     -1
    -1 -1  1  1 -1  1     -1      -1      1
    -1 -1  1  1  1 -1     -1      -1      1
    -1 -1  1  1  1  1      1       1     -1
    -1  1 -1 -1 -1 -1     -1      -1      1
    -1  1 -1 -1 -1  1      1       1     -1
    -1  1 -1 -1  1 -1      1       1     -1
    -1  1 -1 -1  1  1     -1      -1      1
    -1  1 -1  1 -1 -1      1       1     -1
    -1  1 -1  1 -1  1     -1      -1      1
    -1  1 -1  1  1 -1     -1      -1      1
    -1  1 -1  1  1  1      1       1     -1
    -1  1  1 -1 -1 -1      1       1     -1
    -1  1  1 -1 -1  1     -1      -1      1
    -1  1  1 -1  1 -1     -1      -1      1
    -1  1  1 -1  1  1      1       1     -1
    -1  1  1  1 -1 -1     -1      -1      1
    -1  1  1  1 -1  1      1       1     -1
    -1  1  1  1  1 -1      1       1     -1
    -1  1  1  1  1  1     -1      -1      1
     1 -1 -1 -1 -1 -1     -1      -1      1
     1 -1 -1 -1 -1  1      1       1     -1
     1 -1 -1 -1  1 -1      1       1     -1
     1 -1 -1 -1  1  1     -1      -1      1
     1 -1 -1  1 -1 -1      1       1     -1
     1 -1 -1  1 -1  1     -1      -1      1
     1 -1 -1  1  1 -1     -1      -1      1
     1 -1 -1  1  1  1      1       1     -1
     1 -1  1 -1 -1 -1      1       1     -1
     1 -1  1 -1 -1  1     -1      -1      1
     1 -1  1 -1  1 -1     -1      -1      1
     1 -1  1 -1  1  1      1       1     -1
     1 -1  1  1 -1 -1     -1      -1      1
     1 -1  1  1 -1  1      1       1     -1
     1 -1  1  1  1 -1      1       1     -1
     1 -1  1  1  1  1     -1      -1      1
     1  1 -1 -1 -1 -1      1       1     -1
     1  1 -1 -1 -1  1     -1      -1      1
     1  1 -1 -1  1 -1     -1      -1      1
     1  1 -1 -1  1  1      1       1     -1
     1  1 -1  1 -1 -1     -1      -1      1
     1  1 -1  1 -1  1      1       1     -1
     1  1 -1  1  1 -1      1       1     -1
     1  1 -1  1  1  1     -1      -1      1
     1  1  1 -1 -1 -1     -1      -1      1
     1  1  1 -1 -1  1      1       1     -1
     1  1  1 -1  1 -1      1       1     -1
     1  1  1 -1  1  1     -1      -1      1
     1  1  1  1 -1 -1      1       1     -1
     1  1  1  1 -1  1     -1      -1      1
     1  1  1  1  1 -1     -1      -1      1
     1  1  1  1  1  1      1       1     -1

## C   Square discriminants

Independent scan of e. Only integral roots shown. Penultimate column must be nonnegative, last must vanish.

       e lambda      d      r    57-d     rem
     982  -1061   1064      3   -1007     920
    1288   -449    456      7    -399     400
    1317   -391    399      8    -342      48
    1438   -149    168     19    -111     147
    1447   -131    152     21     -95      85
    1458   -109    133     24     -76      29
    1512     -1     57     56       0      43
    1513      1     56     57       1      70
    1567    109     24    133      33     128
    1578    131     21    152      36      88
    1587    149     19    168      38      40
    1708    391      8    399      49     359
    1737    449      7    456      50      63
    2043   1061      3   1064      54     147

