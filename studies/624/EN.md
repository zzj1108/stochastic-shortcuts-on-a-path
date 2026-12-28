# Squared pentagon deviations and vertexwise Petersen counts

Zijia Zhang · 2026-12-28 · Working paper. Research, writing and formalization assisted by ChatGPT.

Revision 2. We withdraw the first version's identification of even cells with negative hexagons in Section 3. The correction now uses disagreement between both alternating transports.

In a hypothetical degree-57 Moore graph of diameter two, for any signing we recover the number of negative hexagons through a vertex from pentagons at angles with that vertex as endpoint. In the all-odd setting of Study 623 this gives a Petersen test at each vertex and quantitative bounds for the number of negative hexagon incidences.

## 1   Two different domains of summation

A nonedge uv identifies the angle through its unique common neighbour. There are M equal to 5187000 nonedges. Fix v. Exactly 1596 angles are centred at v and 3192 have v as an endpoint. Subscripts c and d denote these two sums respectively.

Write m for the number of negative pentagons among the 56 containing an angle and n for the number of negative hexagons among its 3080 hexagons. A negative cycle has negative edge product. Let Q be the square of m less 28, that is, the squared deviation from 28. Our count is

    sum_c n = sum_d m(56-m) = 3192*784 - sum_d Q

## 2   Decomposition by opposite vertices

Fix uv and pair the remaining neighbours x(i),y(i) after deleting the common point o. There are 56 three-step paths from u to v. None can pass internally through o since that would create a triangle. Adding u,o,v completes each to a pentagon.

Take two of the paths. The matching makes them internally disjoint and their union is a hexagon with u,v opposite. Conversely such a hexagon determines exactly this pair. The two common edges cancel from the pentagon product. A negative hexagon therefore requires one pentagon of each sign.

The opposite vertex on a hexagon through v cannot be adjacent to v since there would be a quadrangle. Counting by this opposite vertex records each negative hexagon once. Counting by the two cycle neighbours at v also records it once. This proves the identity without a local factor of three or six.

## 3   Introducing genuine matchings

Now use the signs of Study 623 and assume all concurrent transports odd. At each nonedge let e count even cell permutations and T count all transpositions in the cell permutations. A hexagon has two alternating triples. Each transport bit adds three nonedge bits, each one plus two directed D bits by Study 623. Adding both triples cancels the constants and uses each edge in both directions. Thus a negative hexagon is exactly a disagreement of the two transport parities.

Let f count even transports on the other triple and g count simultaneous even transports. Then

    n = e + f - 2g

Let p count Petersen copies through this nonedge and put a=T-n. Classifying centres of reversed arcs as in Study 443 gives T+p=1540. The correction a retains the information of the second triple.

Each Petersen copy through v gives three angles centred there. Conversely a copy containing both endpoints contains their unique centre by diameter two of the Petersen graph. Writing P(v) for copies through v, we obtain

    3P(v) = sum_d Q - 44688 - sum_c a
    44688 = 3192*784 - 1596*1540 = 3192*14

## 4   Applying the vertex test

A single vertex with square sum exceeding 44688 plus its centred correction already gives a copy. An upper bound U for that correction can be substituted and the result divided by three with upward rounding. Summing nonnegative local lower bounds and rounding up after division by ten also bounds the global count since each copy has ten vertices.

For instance if every endpoint angle has m at distance at least five from 28 and the centred correction is nonpositive, that vertex has at least 11704 copies. This is a test threshold. We have not proved that such a vertex must exist.

## 5   Global restrictions and zero count

Summing over vertices counts endpoint terms twice and centre terms once. Study 623 makes m odd, so the product of m and its complement lies between 55 and 783 and is seven modulo eight. Sums below run over unordered nonedges.

    30P = 2 sum Q - 145236000 - sum a
    110M <= sum n <= 1566M         sum n = 14M mod 16

If all centred corrections and P vanish, the 3192 odd squares at every point have mean 14. This alone has no divisibility contradiction. Taking 2194 nines and 998 copies of 25 overshoots by eight, with 997.5 copies of 25 required. Replacing one nine by one gives 2193 nines, one unit and 998 copies of 25, totalling 44688.

The integer example satisfies a single square sum and supplies no edge signing realizing the values simultaneously. A further obstruction must use additional compatibility.

## 6   Reproduction and scope

The program generates 57 signings including a positive control on each of the Moore graphs of degrees three and seven. One algorithm directly finds the middle vertex of a four-step complement from two distinct indices. The other uses only pentagon sign mixtures. The counts are compared at every vertex. The last appendix covers all odd values at degree 57.

Lean proves the scalar decomposition, odd domain bounds, finite list sums, the vertex and global formulas given the multiplicity relations, and the strict threshold. The hexagon bijection and matching interpretation are written proofs.

## A   Two enumerations    d = 3

Seed, negative edges and hexagons, angle sum, vertex extrema and count at vertex zero.

      k  edges    hex    angles   min    max   at 0
      0      0       0       0     0      0      0
      1      8       4      24     2      4      2
      2      8       6      36     2      4      4
      3      7       4      24     2      4      2
      4      7       4      24     2      4      2
      5      6       4      24     2      4      4
      6      8       6      36     2      4      2
      7      5       6      36     2      4      4
      8      6       6      36     2      4      4
      9      9       6      36     2      4      4
     10      8       4      24     2      4      2
     11      8       6      36     2      4      2
     12     10       6      36     2      4      4
     13      4       6      36     2      4      2
     14     10       4      24     2      4      4
     15      5       4      24     2      4      2
     16     10       4      24     2      4      2
     17     10       4      24     2      4      2
     18      9       4      24     2      4      2
     19      9       6      36     2      4      4
     20      8       4      24     2      4      2
     21      7      10      60     6      6      6
     22      5       4      24     2      4      2
     23      8       4      24     2      4      2
     24      4      10      60     6      6      6
     25      7       0       0     0      0      0
     26      4       6      36     2      4      4
     27      9       4      24     2      4      4
     28      3       6      36     2      4      4
     29      8       4      24     2      4      2
     30      5       6      36     2      4      4
     31      2       6      36     2      4      4
     32      6       6      36     2      4      4
     33     10       4      24     2      4      2
     34      8       4      24     2      4      2
     35      8       4      24     2      4      2
     36      8       6      36     2      4      2
     37      8       6      36     2      4      4
     38     11       4      24     2      4      4
     39      7       4      24     2      4      2
     40      6       6      36     2      4      4
     41      8       4      24     2      4      2
     42      2       6      36     2      4      4
     43      9       6      36     2      4      4
     44      6       6      36     2      4      4
     45      9       4      24     2      4      2
     46      4       4      24     2      4      2
     47     10       6      36     2      4      4
     48      5       4      24     2      4      2
     49      8       4      24     2      4      2
     50      9       4      24     2      4      4
     51      8       4      24     2      4      2
     52      8       6      36     2      4      4
     53      7       4      24     2      4      2
     54     10       4      24     2      4      4
     55      9       6      36     2      4      4
     56      6       6      36     2      4      2

## A   Two enumerations    d = 7

Seed, negative edges and hexagons, angle sum, vertex extrema and count at vertex zero.

      k  edges    hex    angles   min    max   at 0
      0      0       0       0     0      0      0
      1     88    2668   16008   290    344    292
      2     80    2630   15780   282    342    302
      3    101    2696   16176   308    346    314
      4     91    2634   15804   288    340    308
      5     97    2618   15708   280    338    314
      6     98    2586   15516   290    340    304
      7     84    2694   16164   296    338    326
      8     82    2628   15768   282    342    304
      9     74    2548   15288   270    332    318
     10     94    2610   15660   286    338    314
     11     75    2630   15780   294    344    306
     12     89    2664   15984   290    344    328
     13     92    2592   15552   282    346    292
     14     93    2622   15732   286    336    322
     15     95    2662   15972   298    348    332
     16     88    2658   15948   300    338    322
     17     89    2710   16260   304    346    308
     18     92    2602   15612   282    336    304
     19     92    2714   16284   306    348    312
     20     77    2624   15744   298    336    310
     21     81    2640   15840   290    344    330
     22     82    2576   15456   284    334    326
     23     90    2638   15828   274    342    312
     24     86    2594   15564   286    336    318
     25     81    2648   15888   288    342    330
     26     72    2632   15792   292    338    332
     27     83    2648   15888   286    340    324
     28     82    2618   15708   292    336    318
     29     83    2594   15564   284    338    316
     30     90    2672   16032   294    348    306
     31     80    2680   16080   304    346    304
     32     72    2636   15816   300    342    308
     33     92    2670   16020   304    338    320
     34     98    2652   15912   302    336    310
     35     89    2682   16092   304    344    324
     36     89    2636   15816   294    338    310
     37     77    2658   15948   292    340    320
     38     92    2618   15708   284    340    326
     39     82    2576   15456   288    342    302
     40     80    2562   15372   262    332    310
     41     80    2582   15492   286    344    312
     42     75    2616   15696   294    342    314
     43     78    2606   15636   280    340    304
     44     81    2622   15732   286    344    298
     45     86    2660   15960   298    344    326
     46     86    2592   15552   276    338    328
     47     91    2576   15456   274    336    308
     48     80    2622   15732   288    340    310
     49     87    2676   16056   300    340    322
     50     83    2696   16176   296    340    312
     51     93    2600   15600   272    336    300
     52     73    2620   15720   288    344    324
     53     90    2652   15912   296    340    312
     54     96    2632   15792   292    338    298
     55     90    2596   15576   290    340    318
     56     74    2594   15564   282    334    322

## B   Odd support

Final columns give net local contribution and normalized odd square.

      m   sq      mix    2mix   sq-14   index
      1    729     55     110    715      91
      3    625    159     318    611      78
      5    529    255     510    515      66
      7    441    343     686    427      55
      9    361    423     846    347      45
     11    289    495     990    275      36
     13    225    559    1118    211      28
     15    169    615    1230    155      21
     17    121    663    1326    107      15
     19     81    703    1406     67      10
     21     49    735    1470     35       6
     23     25    759    1518     11       3
     25      9    775    1550     -5       1
     27      1    783    1566    -13       0
     29      1    783    1566    -13       0
     31      9    775    1550     -5       1
     33     25    759    1518     11       3
     35     49    735    1470     35       6
     37     81    703    1406     67      10
     39    121    663    1326    107      15
     41    169    615    1230    155      21
     43    225    559    1118    211      28
     45    289    495     990    275      36
     47    361    423     846    347      45
     49    441    343     686    427      55
     51    529    255     510    515      66
     53    625    159     318    611      78
     55    729     55     110    715      91

