# Ten pivots generate all even-degree graphs of even size

Zijia Zhang · 2026-12-28 · Working paper. Research, writing and formalization assisted by ChatGPT.

Let X be a hypothetical degree-57 Moore graph of diameter two. Freely select separated triples and take the symmetric difference of their 162-edge graphs of Study 632. The outputs are exactly all even-degree subgraphs of X with even size. In fact at most ten fixed vertices suffice if every selected triple must contain one of them.

Thus if the link between transport permutations and exception selection is discarded, the edge test alone cannot force positivity. We obtain the dimension and a common generation procedure for every target.

## 1   Boundaries on two graphs

Let M be the binary matching matrix of Study 634 from nonedges to host edges. Let B and C respectively return odd-degree vectors of edges and nonedges. A matching at ij uses all neighbours of i and j except their unique common neighbour. Hence

    B M = A C

Fix a target g of even degrees and even size. Study 634 gives a preimage f. The relation puts Cf in the kernel of A. We first make the preimage even-degree in the nonedge graph.

## 2   Star correction without changing the image

For v take S(v) to be all nonedges incident with v. At a fixed host edge xy, if v can label one side there are 56 choices for the other side. Otherwise there are none. Hence M kills S(v). The nonedge degree is 3192, so the star boundary is column v of W.

Study 634 identifies the kernel of A with the image of W. Add stars to cancel Cf, obtaining an even-degree preimage. Conversely the image of any even-degree nonedge set has even degrees by Section 1 and even size because the column weight is even.

## 3   Reducing every cycle to triangles

An even-degree set in the nonedge graph splits into simple cycles by following unused edges along closed trails. A chord splits a cycle into two shorter ones whose symmetric difference cancels the chord. Only chordless cycles remain.

In a chordless cycle of length at least six, vertices one, three and five are pairwise adjacent in the host, impossible. Length is at most five. Avoiding the host closed neighbourhoods of all cycle vertices excludes at most 290 points. Joining a remaining vertex to the cycle in the nonedge graph triangulates it with each new edge used twice.

## 4   Making every triangle separated

For a nonedge triangle x,y,z choose v avoiding the closed neighbourhoods of the three points and their three pair centres. Each of vxy, vyz and vzx is independent, and v misses its pair centre. All are separated and their symmetric difference is the original triangle.

With coincident centres the exclusion has size at most four times 58. Otherwise the six points form a hexagon and each has at most 55 neighbours outside, giving union size at most six plus six times 55, namely 336. This sharper estimate matters for the ten-point result.

## 5   One common pivot set

Consider ordered ten-tuples with repetition. A given triangle fails at all ten positions for at most 336 to the tenth power choices. There are at most 3250 cubed divided by six unordered triangles. The strict inequality below bounds the union of failures below the sample size.

    3250^3 * 336^10 < 6 * 3250^10

Choose a successful tuple and discard repetitions. Apply Section 4 to every triangle from Section 3 with an available point. Applying M and the cancellation of Study 632 proves the claim. The argument gives existence without labelling ten vertices of the hypothetical graph.

## 6   Dimensions and limitations

Connectivity makes the even-degree dimension equal to edges less vertices plus one, as a spanning tree solves all but one degree equation. A pentagon makes even size one additional constraint, giving 89375. The nonedge graph has minimum degree 3192 and is connected too. The kernel dimension on its even-degree space is

    5187000 - 3250 + 1 - 89375 = 5094376

Many formal choices thus map to zero. Actual exceptions depend on the longer even cycles of each transport and are not freely selectable. The appendix obtains the full target dimension 125 at degree seven. Degree three has no private neighbours and gives zero image, outside the large-order pivot estimate.

Lean checks fan cancellation, forbidden-size arithmetic, the strict tuple comparison and dimensions. Star generation, cycle decomposition and the covering argument are in the text.

## A   Separated generators by pivot    d = 3

A triple can be revisited at different pivots. Input and image ranks and remaining target dimension.

      z   visits    input   output     gap
      0        6        6        0       5
      1       12        9        0       5
      2       18       12        0       5
      3       24       15        0       5
      4       30       15        0       5
      5       36       15        0       5
      6       42       15        0       5
      7       48       15        0       5
      8       54       15        0       5
      9       60       15        0       5

## A   Separated generators by pivot    d = 7

A triple can be revisited at different pivots. Input and image ranks and remaining target dimension.

      z   visits    input   output     gap
      0      630      630      119       6
      1     1260      935      124       1
      2     1890      991      125       0
      3     2520     1001      125       0
      4     3150     1001      125       0
      5     3780     1001      125       0
      6     4410     1001      125       0
      7     5040     1001      125       0
      8     5670     1001      125       0
      9     6300     1001      125       0
     10     6930     1001      125       0
     11     7560     1001      125       0
     12     8190     1001      125       0
     13     8820     1001      125       0
     14     9450     1001      125       0
     15    10080     1001      125       0
     16    10710     1001      125       0
     17    11340     1001      125       0
     18    11970     1001      125       0
     19    12600     1001      125       0
     20    13230     1001      125       0
     21    13860     1001      125       0
     22    14490     1001      125       0
     23    15120     1001      125       0
     24    15750     1001      125       0
     25    16380     1001      125       0
     26    17010     1001      125       0
     27    17640     1001      125       0
     28    18270     1001      125       0
     29    18900     1001      125       0
     30    19530     1001      125       0
     31    20160     1001      125       0
     32    20790     1001      125       0
     33    21420     1001      125       0
     34    22050     1001      125       0
     35    22680     1001      125       0
     36    23310     1001      125       0
     37    23940     1001      125       0
     38    24570     1001      125       0
     39    25200     1001      125       0
     40    25830     1001      125       0
     41    26460     1001      125       0
     42    27090     1001      125       0
     43    27720     1001      125       0
     44    28350     1001      125       0
     45    28980     1001      125       0
     46    29610     1001      125       0
     47    30240     1001      125       0
     48    30870     1001      125       0
     49    31500     1001      125       0

## B   Common pivots

Decimal digit lengths, ratio and strict test. The actual comparison uses integers.

      k  num  den           bound    pass
      1   14    5       5.915e+08   False
      2   16    8      6.1152e+07   False
      3   19   12     6.32218e+06   False
      4   21   15          653616   False
      5   24   19         67573.8   False
      6   26   22         6986.09   False
      7   29   26         722.254   False
      8   31   29           74.67   False
      9   34   33         7.71973   False
     10   36   36        0.798101   True
     11   39   40       0.0825114   True
     12   41   43      0.00853041   True
     13   44   47     0.000881913   True
     14   46   50     9.11762e-05   True
     15   49   54     9.42622e-06   True
     16   51   57     9.74526e-07   True
     17   54   61     1.00751e-07   True
     18   57   64     1.04161e-08   True
     19   59   68     1.07686e-09   True
     20   62   72     1.11331e-10   True
     21   64   75     1.15099e-11   True
     22   67   79     1.18995e-12   True
     23   69   82     1.23023e-13   True
     24   72   86     1.27186e-14   True
     25   74   89     1.31491e-15   True

