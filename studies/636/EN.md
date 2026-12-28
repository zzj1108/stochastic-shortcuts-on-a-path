# Matching edges that must survive a sparse nonedge set

Zijia Zhang · 2026-12-28 · Working paper. Research, writing and formalization assisted by ChatGPT.

The even-degree space on nonedges has a large null space in the free model of Study 635. We prove that any nonempty even-degree set of at most 56 pairs leaves at least 56 edges in the symmetric difference of its matchings. The proof counts competing labels vertex by vertex without access to the actual matchings.

## 1   Inputs and target

Let X have parameters (3250,57,0,1) and R be a simple graph of selected nonedges. Let v count its active vertices, r its edges and d(x) its degrees. For xy in R let M(xy) contain the 56 matching edges between the two neighbourhoods. Write G for their symmetric difference.

When R toggles the three pairs from each of several separated triples, each operation changes incidence parity at no vertex. Thus R has even degrees. Study 632 allows the actual exception family or its complement. The initial argument does not require that origin.

## 2   Private edges in one column

A matching edge is private if it occurs in just one selected column. Let m(xy) count private edges in M(xy). Fix x and write an edge ab with a adjacent to x and b adjacent to y. If another column uses this edge, that column has a unique label z on the a side.

When z differs from x it also differs from y, as a is not adjacent to y. For fixed z the point a is forced as the unique centre of x,z by absence of quadrangles. The original matching then recovers b. Thus each label outside x,y accounts for at most one lost private edge.

When z equals x the other column is xw with w another R-neighbour of x. Then b is forced by y,w and each w again explains at most one loss. The two budgets are v less two and d(x) less one.

    m(xy) >= 56-(v-2)-(d(x)-1) = 59-v-d(x)

## 3   Summing at both ends

Exchange x and y to take the better bound and truncate below at zero. Every private edge survives in G and is counted once. Using a plus subscript for positive part gives

    2 size(G) >= sum_x d(x) (59-v-d(x))_+

For a nonempty even-degree R each active vertex has degree at least two. Replace the outside coefficient by two before removing the truncation. The degree sum gives the simpler bound

    size(G) >= v(59-v) - 2r

If v is at most 29, the upper bound v less one on degrees guarantees at least two private edges per pair. This gives at least twice r edges of G even for larger r.

## 4   Threshold and boundary structure

Even degrees imply v at most r. For r from one to 56, v lies between three and 56. The minimum of v times its complement to 59 there is 168. Subtracting at most 112 leaves 56. At exactly 57 pairs with empty G the same estimate forces v equal to 57, with all active degrees two.

At the boundary every label in Section 2 must be used. For each pair xy the other 55 active vertices must reach x through distinct neighbours, all different from the centre of xy. None can be adjacent to x, since triangle freeness would leave no centre.

Consequently the active set is independent in X and no three share a neighbour. At each active x the other 56 vertices use 56 distinct neighbours, leaving a single unused neighbour.

## 5   Applying actual exceptions

Use the genuine selection of Study 632. A nonempty R of at most 56 pairs forces a Petersen copy by Study 631. More generally divide any positive private-edge bound by 1620 and round up. An odd number of exceptions at most 17 gives odd r at most 51 by toggling three pairs, also sufficient.

The empty set needs separate treatment. All four triples on four points use each pair twice, so a nonempty abstract family can give empty R.

## 6   Verification

For each of degrees three and seven the program generates a thousand fixed-seed triangle differences. It computes private counts by literal set differences per column and checks the total bound. The appendices display samples and all support thresholds at degree 57. Lean checks budgets, weighted inequalities, the integer interval and boundary size. The text proves label uniqueness and geometric consequences.

## A   Even samples    d = 3

Symmetric differences of triangles. Check each private-edge bound. First 76 samples shown.

      k    v     r bound  priv   odd
      0    3     3     0     6      6
      1    6     6   -18     6      6
      2    7     7   -28     6      6
      3    5     6   -12     4      6
      4    8    13   -50     0      0
      5    3     3     0     0      0
      6    4     4    -4     6      6
      7    7     7   -28     6      6
      8    8    10   -44     6      8
      9    8     9   -42     0      0
     10    3     3     0     6      6
     11    5     6   -12     0      0
     12    6     7   -20     8      8
     13    8     8   -40     8      8
     14    9    13   -62     4      6
     15    3     3     0     0      0
     16    5     6   -12     4      6
     17    7     7   -28     6      6
     18    8    10   -44     4      6
     19    9    13   -62     4      6
     20    3     3     0     0      0
     21    6     6   -18     0      0
     22    7     9   -32     6      8
     23    8    10   -44     4      6
     24    6     9   -24     0      0
     25    3     3     0     0      0
     26    6     6   -18     6      6
     27    7     7   -28     0      0
     28    5     6   -12     4      6
     29    7     7   -28     6      6
     30    3     3     0     0      0
     31    4     4    -4     0      0
     32    7     9   -32     0      0
     33    5     6   -12     4      6
     34    7     9   -32     6      8
     35    3     3     0     6      6
     36    5     6   -12     0      0
     37    7     7   -28     6      6
     38    4     4    -4     6      6
     39    7     7   -28     4      6
     40    3     3     0     6      6
     41    5     6   -12     4      6
     42    6     7   -20     4      6
     43    6     6   -18     5      6
     44    7    11   -36     4      8
     45    3     3     0     0      0
     46    6     6   -18     6      6
     47    8     9   -42     0      0
     48    8     8   -40     6      6
     49   10    11   -72     7      8
     50    3     3     0     0      0
     51    6     6   -18     0      0
     52    7     9   -32     2      6
     53    7     8   -30     7      8
     54    6     7   -20     8      8
     55    3     3     0     0      0
     56    5     6   -12     0      0
     57    5     7   -14     4      6
     58    9    10   -56     6      8
     59    8     9   -42     7      8
     60    3     3     0     6      6
     61    4     4    -4     0      0
     62    7     7   -28     6      6
     63    9    12   -60     0      0
     64    6     7   -20     0      0
     65    3     3     0     6      6
     66    6     6   -18     6      6
     67    6     7   -20     8      8
     68    7     8   -30     6      6
     69    8    13   -50     5      8
     70    3     3     0     6      6
     71    6     6   -18     0      0
     72    8     9   -42     6      8
     73    8    12   -48     0      0
     74    9    11   -58     8      8
     75    3     3     0     6      6

## A   Even samples    d = 7

Symmetric differences of triangles. Check each private-edge bound. First 76 samples shown.

      k    v     r bound  priv   odd
      0    3     3    12    12     12
      1    6     6     6    24     24
      2    9     9   -18    27     28
      3   10    10   -30    37     38
      4   12    15   -66    51     54
      5    3     3    12    12     12
      6    6     6     6    21     22
      7    9     9   -18    33     34
      8   11    12   -46    40     42
      9   14    15  -100    41     44
     10    3     3    12    18     18
     11    6     6     6    23     24
     12    9     9   -18    37     38
     13   12    12   -60    39     40
     14   15    15  -120    47     48
     15    3     3    12    12     12
     16    6     6     6    24     24
     17    8     9   -10    34     34
     18   11    12   -46    40     42
     19   12    15   -66    39     42
     20    3     3    12    12     12
     21    6     6     6    23     24
     22    9     9   -18    36     36
     23   11    12   -46    41     42
     24   13    15   -82    50     52
     25    3     3    12    12     12
     26    6     6     6    22     22
     27    9     9   -18    40     40
     28   11    12   -46    39     44
     29   15    15  -120    41     44
     30    3     3    12    12     12
     31    6     6     6    23     24
     32    9     9   -18    31     32
     33   11    12   -46    41     42
     34   12    13   -62    42     42
     35    3     3    12    12     12
     36    6     6     6    24     24
     37    8     9   -10    37     38
     38   12    12   -60    40     42
     39   14    15  -100    53     56
     40    3     3    12    12     12
     41    5     6     8    20     20
     42    9     9   -18    36     36
     43   11    12   -46    39     42
     44   13    15   -82    44     50
     45    3     3    12    12     12
     46    6     6     6    24     24
     47    9     9   -18    36     36
     48   11    12   -46    43     46
     49   13    15   -82    44     48
     50    3     3    12    12     12
     51    6     6     6    24     24
     52    9     9   -18    36     36
     53    9    12   -24    32     36
     54   14    15  -100    42     48
     55    3     3    12    12     12
     56    6     6     6    24     24
     57    8     9   -10    36     36
     58   12    12   -60    42     42
     59   15    15  -120    51     54
     60    3     3    12    12     12
     61    6     6     6    24     24
     62    8     9   -10    35     36
     63   11    12   -46    44     46
     64   12    15   -66    53     56
     65    3     3    12    12     12
     66    6     6     6    30     30
     67    8     9   -10    27     28
     68   12    12   -60    40     42
     69   13    15   -82    42     50
     70    3     3    12    12     12
     71    6     6     6    30     30
     72    8     9   -10    31     32
     73   11    12   -46    49     50
     74   13    15   -82    48     50
     75    3     3    12    12     12

## B   Support sizes

Assume r at most 56. Last row is a boundary comparison. Final column bounds r for zero output.

      v   cap   prod    low   zero
      3     3    168    162     84
      4     6    220    208    110
      5    10    270    250    135
      6    15    318    288    159
      7    21    364    322    182
      8    28    408    352    204
      9    36    450    378    225
     10    45    490    400    245
     11    55    528    418    264
     12    56    564    452    282
     13    56    598    486    299
     14    56    630    518    315
     15    56    660    548    330
     16    56    688    576    344
     17    56    714    602    357
     18    56    738    626    369
     19    56    760    648    380
     20    56    780    668    390
     21    56    798    686    399
     22    56    814    702    407
     23    56    828    716    414
     24    56    840    728    420
     25    56    850    738    425
     26    56    858    746    429
     27    56    864    752    432
     28    56    868    756    434
     29    56    870    758    435
     30    56    870    758    435
     31    56    868    756    434
     32    56    864    752    432
     33    56    858    746    429
     34    56    850    738    425
     35    56    840    728    420
     36    56    828    716    414
     37    56    814    702    407
     38    56    798    686    399
     39    56    780    668    390
     40    56    760    648    380
     41    56    738    626    369
     42    56    714    602    357
     43    56    688    576    344
     44    56    660    548    330
     45    56    630    518    315
     46    56    598    486    299
     47    56    564    452    282
     48    56    528    416    264
     49    56    490    378    245
     50    56    450    338    225
     51    56    408    296    204
     52    56    364    252    182
     53    56    318    206    159
     54    56    270    158    135
     55    56    220    108    110
     56    56    168     56     84
     57    56    114      2     57

