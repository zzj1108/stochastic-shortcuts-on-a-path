# At least twenty-four Petersen copies under arraywise swap balance

Zijia Zhang · 2026-12-28 · Working paper. Research, writing and formalization assisted by ChatGPT.

Let X be simple with parameters (3250,57,0,1). At each nonedge uv take the 3080 residual permutations of separated transports. Let T(uv) count all transpositions and e(uv) count even permutations. If T equals e in every array then X contains at least 24 unlabelled induced Petersen copies. If some nonedge belongs to an odd number of copies the bound improves to 32.

A more general result requires only that T less e be even in each array. If the union of endpoints of nonzero corrections has size a, then either P is at least 32 or the following holds.

    250 P >= 102 (57-a)

Here P is the total number of copies. In particular a at most 56 gives positivity. Neither exact balance nor parity agreement has been proved automatic.

## 1   Why swaps occur

Fix uv with unique centre o and label the two bundles by matched neighbours x(i),y(i). For distinct i,j take the unique common neighbour w(i,j) of x(i),y(j). These ordered cells give precisely the separated choices. Matching around the three neighbourhoods and deleting the three designated fixed positions gives a residual permutation on 54 letters.

The cells w(i,j) and w(j,i) have a unique common neighbour. A further neighbour of o gives a Petersen completion, otherwise it gives a swap at another cell. This classification from Study 443 and the inverse-permutation correspondence of revised Study 621 yield the pair identity. Write p for copies through the pair and delta for the correction.

    p + T = 1540      delta = T-e      1540-e = p+delta

When delta is even the matrix Z of nonedge copy parities equals the even-cell parity matrix H. Through Section 5 we use only this agreement.

## 2   Commutation relation for concurrent marks

Let C record the parity of odd concurrent transports per pair. In a neighbourhood of o each copy containing a pair of neighbours contains o. Each copy through o contributes three pairs forming a triangle there. Thus Z has even degrees in each neighbourhood and so does H.

By the revised Study 621, H and C differ by local cuts from switched edge labels L. C also has even local degrees. A cut on 57 points with even degrees is empty since a nontrivial cut has one side of odd size. Hence C equals H, and L is constant on all edges at each vertex. Connectivity makes it globally constant.

All pentagons have the same sign under L. Switching preserves cycle products and each angle lies in 56 pentagons. Study 623 therefore gives the following relation. It holds on edges too, since AC and CA there come from even local row sums, and the diagonal is zero.

    Z + AZ + ZA = 0        over the binary field

## 3   A small intersection lemma

The intersection of two Petersen copies is closed under taking centres of nonadjacent pairs inside either copy. Indeed two common nonadjacent vertices have a unique intermediary in the host. For distinct copies this gives a proper closed set.

A proper closed set has at most five points. For any member x it contains at most two of its nonneighbours. If all three neighbours of x belong then none of its nonneighbours belongs. We give an exhaustive finite proof.

Represent the Petersen graph by two-subsets of a five-set numbered zero through nine in lexicographic order with disjointness as adjacency. For every proper mask check that each outside point has at most one inside neighbour. This is equivalent to closure because two neighbours of one outside point are nonadjacent.

Among 1023 masks there are exactly 78 proper closed sets. The numbers at sizes zero through five are 1, 10, 15, 30, 10 and 12. Appendix A lists them. The local bounds are checked for masks containing zero and transferred by vertex transitivity under permutations of the five-set.

## 4   A nonzero parity matrix forces thirty-two copies

Let U be the nonzero rows of Z and write u for its size. Section 2 shows AZ has no nonzero row outside U. Choose x of minimum copy multiplicity t on U. Let S support column x of Z and have size k. Each copy contributes six nonneighbours, so k is positive, even and at most six times t.

At t equal to one we have k equal to six. At two the two six-sets meet in at most two by Section 3, so k is at least eight. Both S and x lie in U and x lies outside S. Thus u is at least k plus one.

For each host vertex y let m(y) count its neighbours in S. The sum is 57k and the sum of binomial pairs is at most k choose two by uniqueness of common neighbours. For every nonnegative integer m its parity bit is at least m less twice its binomial pair count. Hence

    u >= wt(A Z[:,x]) >= 57k-k(k-1) = k(58-k)
    10P >= tu >= t max {k+1, k(58-k)}

For t from one to nine the finite test of Appendix B gives at least 312. For t at least ten, either k is at least 56 and the first term is at least 57, or the second term is at least 57. Thus P is at least 32.

## 5   Vertices of multiplicity four in the even case

Now suppose Z vanishes. Let Y be the union of copies, retaining only their edges and vertices. Write s for its order and t(x) for copies through x. Each gives three neighbour pairs at x, and each pair has even multiplicity. Hence three times t(x) is even. Multiplicity two would require identical six-sets of nonneighbours at x, contrary to Section 3.

Call multiplicity four low and multiplicity at least six high. At a low vertex x fix one copy. Its six nonneighbours must each appear again among the other three copies. Each can cover at most two, so all three overlaps equal two. The four neighbour triples at x are distinct since identical triples would make that overlap zero.

Four distinct triangles using each edge evenly must be the faces of a tetrahedron. Take the first triangle abc. Each remaining triangle must use one of its edges. Write them abp, bcq, car. Reappearance of ap and bp forces p,q,r to agree. Thus low vertices have degree four in Y, each incident edge belongs to three copies and each pair to two.

## 6   Why high vertices cannot be too sparse

Every edge of Y belongs to at least three copies. A single occurrence would leave a neighbour pair unmatched. With two occurrences the neighbour pairs at both ends must be repeated in those same copies. They then share the edge and two further neighbours at each end, six vertices in all, exceeding the proper closure bound. Consequently every degree in Y is at most its multiplicity.

On a three-step simple path with both internal points low there are three copies through the middle edge. Each side retains two, hence a common copy contains the whole path. The endpoints are at distance at most two in Y.

Suppose a low vertex has no high point within two steps in Y. The shortening shows that its radius-two ball has no outgoing edge. Its component is entirely low, four-regular and of diameter at most two. Girth forces order 17. On the complement of constants its adjacency satisfies the quadratic x squared plus x less three.

The roots are irrational conjugates of equal multiplicity eight. Adding eigenvalue four on constants gives trace four less eight, a contradiction. Every low point therefore lies within two of a high point.

## 7   Total budget and correction support

Let h and l count high and low vertices, and X0 sum high multiplicities. Assign each low vertex to a nearest high one. Each edge from a high point to a low one covers at most that low point and three more. Therefore

    l <= 4 X0       6h <= X0       s = h+l       10P = 4l+X0
    250 P >= 102 s

Study 639 guarantees at least 57 endpoints deviating from baseline 1540. By Section 1 each such endpoint is in Y or in the correction support. Thus s plus a is at least 57. Under exact balance 250P is at least 5814, yielding at least 24 copies. With even but nonzero corrections retain the parameterized version stated at the outset.

## 8   Coverage and open issue

Lean 4.19.0 checks every proper mask for the displayed Petersen adjacency lists, finite budgets for nonzero rows, overlaps at multiplicity four, trace arithmetic for degree four and final rounding. Python reconstructs the graph from two-subsets and tests closure at every vertex by a different criterion. Appendix C enumerates relaxed budgets at 57 vertices.

Translation to matrices, the union graph, path shortening and integral spectral arguments are written proofs. We have no positive bound valid for all such Moore graphs. The remaining test is whether actual matchings can rule out zero Z together with absence of copies when correction support touches at least 57 points.

## A   Every proper closed set

Mask, size, intersections with neighbours and remote points of zero, and vertex list. Apply local bounds when zero belongs.

    mask   size  adj  far   vertices
       0     0    0    0   
       1     1    0    0   0
       2     1    0    1   1
       4     1    0    1   2
       8     1    0    1   3
      16     1    0    1   4
      20     2    0    2   2,4
      24     2    0    2   3,4
      28     3    0    3   2,3,4
      32     1    0    1   5
      34     2    0    2   1,5
      40     2    0    2   3,5
      42     3    0    3   1,3,5
      56     3    0    3   3,4,5
      64     1    0    1   6
      66     2    0    2   1,6
      68     2    0    2   2,6
      70     3    0    3   1,2,6
      84     3    0    3   2,4,6
      98     3    0    3   1,5,6
     128     1    1    0   7
     129     2    1    0   0,7
     136     2    1    1   3,7
     137     3    1    1   0,3,7
     152     3    1    2   3,4,7
     168     3    1    2   3,5,7
     184     4    1    3   3,4,5,7
     192     2    1    1   6,7
     193     3    1    1   0,6,7
     194     3    1    2   1,6,7
     196     3    1    2   2,6,7
     198     4    1    3   1,2,6,7
     200     3    1    2   3,6,7
     201     4    1    2   0,3,6,7
     220     5    1    4   2,3,4,6,7
     234     5    1    4   1,3,5,6,7
     256     1    1    0   8
     257     2    1    0   0,8
     260     2    1    1   2,8
     261     3    1    1   0,2,8
     276     3    1    2   2,4,8
     288     2    1    1   5,8
     289     3    1    1   0,5,8
     290     3    1    2   1,5,8
     292     3    1    2   2,5,8
     293     4    1    2   0,2,5,8
     296     3    1    2   3,5,8
     298     4    1    3   1,3,5,8
     316     5    1    4   2,3,4,5,8
     324     3    1    2   2,6,8
     340     4    1    3   2,4,6,8
     358     5    1    4   1,2,5,6,8
     385     3    2    0   0,7,8
     425     5    2    2   0,3,5,7,8
     453     5    2    2   0,2,6,7,8
     512     1    1    0   9
     513     2    1    0   0,9
     514     2    1    1   1,9
     515     3    1    1   0,1,9
     528     2    1    1   4,9
     529     3    1    1   0,4,9
     530     3    1    2   1,4,9
     531     4    1    2   0,1,4,9
     532     3    1    2   2,4,9
     536     3    1    2   3,4,9
     540     4    1    3   2,3,4,9
     546     3    1    2   1,5,9
     570     5    1    4   1,3,4,5,9
     578     3    1    2   1,6,9
     598     5    1    4   1,2,4,6,9
     610     4    1    3   1,5,6,9
     641     3    2    0   0,7,9
     665     5    2    2   0,3,4,7,9
     707     5    2    2   0,1,6,7,9
     769     3    2    0   0,8,9
     789     5    2    2   0,2,4,8,9
     803     5    2    2   0,1,5,8,9
     897     4    3    0   0,7,8,9

## B   Support with a nonzero row

Minimum multiplicity t, parity-row weight k and support bound u.

      t    k   oddN      u      tu  lower
      1    6    312    312     312     32
      2    8    400    400     800     80
      2   10    480    480     960     96
      2   12    552    552    1104    111
      3    2    112    112     336     34
      3    4    216    216     648     65
      3    6    312    312     936     94
      3    8    400    400    1200    120
      3   10    480    480    1440    144
      3   12    552    552    1656    166
      3   14    616    616    1848    185
      3   16    672    672    2016    202
      3   18    720    720    2160    216
      4    2    112    112     448     45
      4    4    216    216     864     87
      4    6    312    312    1248    125
      4    8    400    400    1600    160
      4   10    480    480    1920    192
      4   12    552    552    2208    221
      4   14    616    616    2464    247
      4   16    672    672    2688    269
      4   18    720    720    2880    288
      4   20    760    760    3040    304
      4   22    792    792    3168    317
      4   24    816    816    3264    327
      5    2    112    112     560     56
      5    4    216    216    1080    108
      5    6    312    312    1560    156
      5    8    400    400    2000    200
      5   10    480    480    2400    240
      5   12    552    552    2760    276
      5   14    616    616    3080    308
      5   16    672    672    3360    336
      5   18    720    720    3600    360
      5   20    760    760    3800    380
      5   22    792    792    3960    396
      5   24    816    816    4080    408
      5   26    832    832    4160    416
      5   28    840    840    4200    420
      5   30    840    840    4200    420
      6    2    112    112     672     68
      6    4    216    216    1296    130
      6    6    312    312    1872    188
      6    8    400    400    2400    240
      6   10    480    480    2880    288
      6   12    552    552    3312    332
      6   14    616    616    3696    370
      6   16    672    672    4032    404
      6   18    720    720    4320    432
      6   20    760    760    4560    456
      6   22    792    792    4752    476
      6   24    816    816    4896    490
      6   26    832    832    4992    500
      6   28    840    840    5040    504
      6   30    840    840    5040    504
      6   32    832    832    4992    500
      6   34    816    816    4896    490
      6   36    792    792    4752    476
      7    2    112    112     784     79
      7    4    216    216    1512    152
      7    6    312    312    2184    219
      7    8    400    400    2800    280
      7   10    480    480    3360    336
      7   12    552    552    3864    387
      7   14    616    616    4312    432
      7   16    672    672    4704    471
      7   18    720    720    5040    504
      7   20    760    760    5320    532
      7   22    792    792    5544    555
      7   24    816    816    5712    572
      7   26    832    832    5824    583
      7   28    840    840    5880    588
      7   30    840    840    5880    588
      7   32    832    832    5824    583
      7   34    816    816    5712    572
      7   36    792    792    5544    555
      7   38    760    760    5320    532
      7   40    720    720    5040    504
      7   42    672    672    4704    471
      8    2    112    112     896     90
      8    4    216    216    1728    173
      8    6    312    312    2496    250
      8    8    400    400    3200    320
      8   10    480    480    3840    384
      8   12    552    552    4416    442
      8   14    616    616    4928    493
      8   16    672    672    5376    538
      8   18    720    720    5760    576
      8   20    760    760    6080    608
      8   22    792    792    6336    634
      8   24    816    816    6528    653
      8   26    832    832    6656    666
      8   28    840    840    6720    672
      8   30    840    840    6720    672
      8   32    832    832    6656    666
      8   34    816    816    6528    653
      8   36    792    792    6336    634
      8   38    760    760    6080    608
      8   40    720    720    5760    576
      8   42    672    672    5376    538
      8   44    616    616    4928    493
      8   46    552    552    4416    442
      8   48    480    480    3840    384
      9    2    112    112    1008    101
      9    4    216    216    1944    195
      9    6    312    312    2808    281
      9    8    400    400    3600    360
      9   10    480    480    4320    432
      9   12    552    552    4968    497
      9   14    616    616    5544    555
      9   16    672    672    6048    605
      9   18    720    720    6480    648
      9   20    760    760    6840    684
      9   22    792    792    7128    713
      9   24    816    816    7344    735
      9   26    832    832    7488    749
      9   28    840    840    7560    756
      9   30    840    840    7560    756
      9   32    832    832    7488    749
      9   34    816    816    7344    735
      9   36    792    792    7128    713
      9   38    760    760    6840    684
      9   40    720    720    6480    648
      9   42    672    672    6048    605
      9   44    616    616    5544    555
      9   46    552    552    4968    497
      9   48    480    480    4320    432
      9   50    400    400    3600    360
      9   52    312    312    2808    281
      9   54    216    216    1944    195
     10    2    112    112    1120    112
     10    4    216    216    2160    216
     10    6    312    312    3120    312
     10    8    400    400    4000    400
     10   10    480    480    4800    480
     10   12    552    552    5520    552
     10   14    616    616    6160    616
     10   16    672    672    6720    672
     10   18    720    720    7200    720
     10   20    760    760    7600    760
     10   22    792    792    7920    792
     10   24    816    816    8160    816
     10   26    832    832    8320    832
     10   28    840    840    8400    840
     10   30    840    840    8400    840
     10   32    832    832    8320    832
     10   34    816    816    8160    816
     10   36    792    792    7920    792
     10   38    760    760    7600    760
     10   40    720    720    7200    720
     10   42    672    672    6720    672
     10   44    616    616    6160    616
     10   46    552    552    5520    552
     10   48    480    480    4800    480
     10   50    400    400    4000    400
     10   52    312    312    3120    312
     10   54    216    216    2160    216
     10   56    112    112    1120    112
     10   58      0     59     590     59
     10   60   -120     61     610     61

## C   High multiplicity at 57 vertices

Relaxation retaining multiplicity, evenness and two-step coverage. Minima need not be realizable.

      h    l     x    sum  lower
      1   56    14    238     24
      2   55    14    234     24
      3   54    18    234     24
      4   53    24    236     24
      5   52    30    238     24
      6   51    36    240     24
      7   50    42    242     25
      8   49    48    244     25
      9   48    54    246     25
     10   47    60    248     25
     11   46    66    250     25
     12   45    72    252     26
     13   44    78    254     26
     14   43    84    256     26
     15   42    90    258     26
     16   41    96    260     26
     17   40   102    262     27
     18   39   108    264     27
     19   38   114    266     27
     20   37   120    268     27
     21   36   126    270     27
     22   35   132    272     28
     23   34   138    274     28
     24   33   144    276     28
     25   32   150    278     28
     26   31   156    280     28
     27   30   162    282     29
     28   29   168    284     29
     29   28   174    286     29
     30   27   180    288     29
     31   26   186    290     29
     32   25   192    292     30
     33   24   198    294     30
     34   23   204    296     30
     35   22   210    298     30
     36   21   216    300     30
     37   20   222    302     31
     38   19   228    304     31
     39   18   234    306     31
     40   17   240    308     31
     41   16   246    310     31
     42   15   252    312     32
     43   14   258    314     32
     44   13   264    316     32
     45   12   270    318     32
     46   11   276    320     32
     47   10   282    322     33
     48    9   288    324     33
     49    8   294    326     33
     50    7   300    328     33
     51    6   306    330     33
     52    5   312    332     34
     53    4   318    334     34
     54    3   324    336     34
     55    2   330    338     34
     56    1   336    340     34
     57    0   342    342     35

