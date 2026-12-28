# Vertex support required for deviations from a constant even-cell count

Zijia Zhang · 2026-12-28 · Working paper. Research, writing and formalization assisted by ChatGPT.

In the hypothetical degree-57 Moore graph fix any nonnegative even number b0 below 3080. Mark a nonedge if its even-cell count e differs from b0. We prove the marked endpoints cover at least 57 distinct vertices. At least 29 arrays must deviate, and even arbitrarily many deviations cannot be confined to 56 vertices.

## 1   Support of the parity matrix

Work first over the binary field. Write H for the parities of e, C for the parities of odd concurrent counts and A for adjacency. In Study 638, D records local matching sums, B is D plus its transpose, d the row sums of B, and L the edge bits after switching B by d.

The nonedge identity of revised Study 621 holds on the whole matrix, as the extra terms vanish on edges by absence of triangles and cancel on the diagonal. Study 623 gives the second equation.

    H = C + AL + LA
    C+AC+CA = (I+A) B (I+A) + JB + BJ

The row sums of C vanish. Multiply the second equation on the left by A and use its square A plus J to get ACA equal to JBA plus ABJ. L has row sums Ad, which are fixed by A since d sums to zero. Thus

    A H A = A C A + J L A + A L J = 0

## 2   Parity vanishes on small support

Let S be the marked endpoint set and s its size. Suppose s at most 56. As b0 is even, rows and columns of H vanish off S. Every nonzero vector killed by A has weight at least 58. At a support point all 57 neighbours need another support point for even incidence, and the witnesses are distinct by absence of quadrangles.

Each column of HA is supported in S and killed by A, so HA vanishes. Transpose and use the same distance bound again to obtain zero H. We may now apply Sections 1 through 3 of Study 638, which need only uniform parity at each centre.

## 3   Remainder commuting with the oriented matrix

Return to the reals. Take the symmetric or skew lift G and the nonedge matching sign matrix T of Study 638. Set

    T = G^T G - 57I
    Q = T^2 - (2b0-3025) T - 3192I

Q is symmetric with zero diagonal and commutes with G. At nonedges xy its value is twice the deviation of e from b0 times T(xy). Thus the nonedge support is exactly the marked pairs. Write r(x,y) for Q(xy) divided by G(xy) on edges.

Call points outside S good. For any path u,w,v with good endpoints, commutation at uv has only one product on each side. It gives equality of r(u,w) and r(w,v). The middle point need not be good.

## 4   Common ratios on the good subgraph

Two nonadjacent good points have one two-step path and 56 three-step paths from the matching, all internally disjoint. Removing at most 56 vertices cannot break them all. The good subgraph is connected and has at least 3194 vertices.

For symmetric G the ratios agree along incident edges, giving a common h. For skew G at any good point with three good neighbours the outgoing ratios are pairwise negatives, hence zero. Such a point exists since losing at least 55 neighbours at every good point would require more than 56 times 57 crossing edges. Connectivity propagates zero h.

## 5   Propagating to edges meeting S

Fix a marked vertex v with q marked neighbours and r marked nonedge partners. The classes are disjoint, so q plus r is at most s less one. There are 56 times the quantity 57 less q paths v,w,y through good neighbours w, all with distinct endpoints.

Discard marked endpoints at cost at most s less one. Then discard endpoints adjacent to a marked partner. Each partner has a neighbour that is its centre with v and therefore cannot be a distance-two endpoint. This costs at most 56r more.

    56(57-q) - (s-1) - 56r >= 57

Choose a surviving path. Commutation at v,y meets no nonedge error since y is good and its neighbourhood avoids every marked partner of v. Thus r(v,w) equals h. Pair w with each other good neighbour through v to propagate the boundary ratios, using zero h in the skew case.

## 6   Removing the residual support

The matrix Q less hG is now supported on S times S and still commutes with G. Among the 57 neighbours of v in S's ambient graph at most s less one lie in S or touch another marked point. Each other marked point blocks itself if adjacent to v and otherwise blocks the unique common neighbour.

Take an unblocked good neighbour x. In row x the commutation equation has one side zero and the other the vth row times a sign. The vth row vanishes. Running through S gives Q equal to hG and removes all deviations. Study 638 forces b0 to be 3080, contrary to choice.

## 7   Application and checks

Let a count endpoints supporting a nonzero difference between cell swap totals and even-cell counts. Take b0 equal to 1540. By Study 443 every deviation requires either a nonzero correction or a copy, giving 57 at most a plus ten times P. In particular a at most 56 forces positivity.

The program checks 30856 blocking budgets and disjoint paths in smaller graphs. Lean checks capacities, ratio propagation and final arithmetic. The text proves commutation, connectivity and support constructions.

## A   Reaching affected vertices

Enumerate all q,r at each support size. Last columns give extremes of the lower bound for usable paths.

       s   cases paths    min    max
       1      1    56   3192   3192
       2      3    55   3135   3191
       3      6    54   3078   3190
       4     10    53   3021   3189
       5     15    52   2964   3188
       6     21    51   2907   3187
       7     28    50   2850   3186
       8     36    49   2793   3185
       9     45    48   2736   3184
      10     55    47   2679   3183
      11     66    46   2622   3182
      12     78    45   2565   3181
      13     91    44   2508   3180
      14    105    43   2451   3179
      15    120    42   2394   3178
      16    136    41   2337   3177
      17    153    40   2280   3176
      18    171    39   2223   3175
      19    190    38   2166   3174
      20    210    37   2109   3173
      21    231    36   2052   3172
      22    253    35   1995   3171
      23    276    34   1938   3170
      24    300    33   1881   3169
      25    325    32   1824   3168
      26    351    31   1767   3167
      27    378    30   1710   3166
      28    406    29   1653   3165
      29    435    28   1596   3164
      30    465    27   1539   3163
      31    496    26   1482   3162
      32    528    25   1425   3161
      33    561    24   1368   3160
      34    595    23   1311   3159
      35    630    22   1254   3158
      36    666    21   1197   3157
      37    703    20   1140   3156
      38    741    19   1083   3155
      39    780    18   1026   3154
      40    820    17    969   3153
      41    861    16    912   3152
      42    903    15    855   3151
      43    946    14    798   3150
      44    990    13    741   3149
      45   1035    12    684   3148
      46   1081    11    627   3147
      47   1128    10    570   3146
      48   1176     9    513   3145
      49   1225     8    456   3144
      50   1275     7    399   3143
      51   1326     6    342   3142
      52   1378     5    285   3141
      53   1431     4    228   3140
      54   1485     3    171   3139
      55   1540     2    114   3138
      56   1596     1     57   3137

## B   Worst blocking    s = 28

Maximal r for fixed q. Counts of paths, affected endpoints and neighbour obstructions.

      q   r  paths    end   adj    safe
      0  27   3192     27   1512   1653
      1  26   3136     27   1456   1653
      2  25   3080     27   1400   1653
      3  24   3024     27   1344   1653
      4  23   2968     27   1288   1653
      5  22   2912     27   1232   1653
      6  21   2856     27   1176   1653
      7  20   2800     27   1120   1653
      8  19   2744     27   1064   1653
      9  18   2688     27   1008   1653
     10  17   2632     27    952   1653
     11  16   2576     27    896   1653
     12  15   2520     27    840   1653
     13  14   2464     27    784   1653
     14  13   2408     27    728   1653
     15  12   2352     27    672   1653
     16  11   2296     27    616   1653
     17  10   2240     27    560   1653
     18   9   2184     27    504   1653
     19   8   2128     27    448   1653
     20   7   2072     27    392   1653
     21   6   2016     27    336   1653
     22   5   1960     27    280   1653
     23   4   1904     27    224   1653
     24   3   1848     27    168   1653
     25   2   1792     27    112   1653
     26   1   1736     27     56   1653
     27   0   1680     27      0   1653

## B   Worst blocking    s = 45

Maximal r for fixed q. Counts of paths, affected endpoints and neighbour obstructions.

      q   r  paths    end   adj    safe
      0  44   3192     44   2464    684
      1  43   3136     44   2408    684
      2  42   3080     44   2352    684
      3  41   3024     44   2296    684
      4  40   2968     44   2240    684
      5  39   2912     44   2184    684
      6  38   2856     44   2128    684
      7  37   2800     44   2072    684
      8  36   2744     44   2016    684
      9  35   2688     44   1960    684
     10  34   2632     44   1904    684
     11  33   2576     44   1848    684
     12  32   2520     44   1792    684
     13  31   2464     44   1736    684
     14  30   2408     44   1680    684
     15  29   2352     44   1624    684
     16  28   2296     44   1568    684
     17  27   2240     44   1512    684
     18  26   2184     44   1456    684
     19  25   2128     44   1400    684
     20  24   2072     44   1344    684
     21  23   2016     44   1288    684
     22  22   1960     44   1232    684
     23  21   1904     44   1176    684
     24  20   1848     44   1120    684
     25  19   1792     44   1064    684
     26  18   1736     44   1008    684
     27  17   1680     44    952    684
     28  16   1624     44    896    684
     29  15   1568     44    840    684
     30  14   1512     44    784    684
     31  13   1456     44    728    684
     32  12   1400     44    672    684
     33  11   1344     44    616    684
     34  10   1288     44    560    684
     35   9   1232     44    504    684
     36   8   1176     44    448    684
     37   7   1120     44    392    684
     38   6   1064     44    336    684
     39   5   1008     44    280    684
     40   4    952     44    224    684
     41   3    896     44    168    684
     42   2    840     44    112    684
     43   1    784     44     56    684
     44   0    728     44      0    684

## B   Worst blocking    s = 56

Maximal r for fixed q. Counts of paths, affected endpoints and neighbour obstructions.

      q   r  paths    end   adj    safe
      0  55   3192     55   3080     57
      1  54   3136     55   3024     57
      2  53   3080     55   2968     57
      3  52   3024     55   2912     57
      4  51   2968     55   2856     57
      5  50   2912     55   2800     57
      6  49   2856     55   2744     57
      7  48   2800     55   2688     57
      8  47   2744     55   2632     57
      9  46   2688     55   2576     57
     10  45   2632     55   2520     57
     11  44   2576     55   2464     57
     12  43   2520     55   2408     57
     13  42   2464     55   2352     57
     14  41   2408     55   2296     57
     15  40   2352     55   2240     57
     16  39   2296     55   2184     57
     17  38   2240     55   2128     57
     18  37   2184     55   2072     57
     19  36   2128     55   2016     57
     20  35   2072     55   1960     57
     21  34   2016     55   1904     57
     22  33   1960     55   1848     57
     23  32   1904     55   1792     57
     24  31   1848     55   1736     57
     25  30   1792     55   1680     57
     26  29   1736     55   1624     57
     27  28   1680     55   1568     57
     28  27   1624     55   1512     57
     29  26   1568     55   1456     57
     30  25   1512     55   1400     57
     31  24   1456     55   1344     57
     32  23   1400     55   1288     57
     33  22   1344     55   1232     57
     34  21   1288     55   1176     57
     35  20   1232     55   1120     57
     36  19   1176     55   1064     57
     37  18   1120     55   1008     57
     38  17   1064     55    952     57
     39  16   1008     55    896     57
     40  15    952     55    840     57
     41  14    896     55    784     57
     42  13    840     55    728     57
     43  12    784     55    672     57
     44  11    728     55    616     57
     45  10    672     55    560     57
     46   9    616     55    504     57
     47   8    560     55    448     57
     48   7    504     55    392     57
     49   6    448     55    336     57
     50   5    392     55    280     57
     51   4    336     55    224     57
     52   3    280     55    168     57
     53   2    224     55    112     57
     54   1    168     55     56     57
     55   0    112     55      0     57

