# Lower bounds for Petersen copies from exceptional even cycles

Zijia Zhang · 2026-12-28 · Working paper. Research, writing and formalization assisted by ChatGPT.

In a hypothetical Moore graph of degree 57 and diameter two, let P count induced Petersen copies and F count even concurrent transports. Let D count separated triples whose residual transport after removing the three fixed points has an even number of even cycles of length at least four. Triples are unordered. We prove

    30P + 3D + 3F >= 2548000

In particular P is positive if the combined exceptions number at most 849333. We do not have an unconditional upper bound on them. We give stronger local and triangle versions and an independent partition check.

## 1   Three statistics at one angle

Each nonedge uv has a unique common neighbour o and specifies the angle u,o,v. Order neighbourhoods and use the matching fixing o as transport. The cyclic composition at three independent vertices changes by conjugation or inversion on changing start or direction. Hence sign, transpositions and all cycle counts are well defined.

If the third point is adjacent to o call the triple concurrent. The remaining independent choices are separated. The two counts are 55 and 3080 respectively. Section 2 of the revised Study 621 identifies the residual separated transport with the inverse of a cell permutation on 54 letters.

Let p count copies containing the nonedge, e the even separated permutations and d the separated exceptions there. For a separated choice write t for transpositions, h for longer even cycles and b for the indicator of even sign. Each even length cycle contributes one negative sign, so

    b = 1+t+h mod 2       t+b = [h even] mod 2

## 2   Local cost of a change in parity

Study 443 classifies reversed arc pairs by their unique centre. A branch centre gives a Petersen copy and a cell centre gives a swap. Since there are 1540 pairs, p plus the separated sum of t is even. Adding the preceding congruences yields

    p + d = e mod 2          p + d >= [e odd]

The cost counts an exceptional triple once regardless of its transposition count. If t and b differ by two, there is a numerical discrepancy but no parity cost.

Let R count angles with odd e. Among 45 pairs in a Petersen graph, removing its 15 edges leaves 30 angles. Each separated triple supplies exactly three pairs. Hence

    30P + 3D >= R

## 3   Estimating R from concurrent signs

On the 57 neighbours of o put an edge in H for odd e. The revised Study 621 derives from Latin parity that the edge count on each triple of H has the parity of its concurrent transport. Only this fact is needed below.

First take a bound independent of rarity. Sum over centres, writing O for odd concurrent transports, W for complete triples of H and V for triples with exactly two edges. Every edge occurs in 55 triples, so

    55R = O + 2W + 2V

When O is small this identity still works with observed values of d. Near maximum O we can improve on treating every odd triple as having just one edge.

## 4   Bipartition and missing marks

Let C record the parity of odd concurrent transports at each pair. By Study 621 the bits of H differ from C by a cut, so a binary label splits the 57 neighbours into two classes. For all-one C, H consists of both within-class cliques. With m zero entries at most m within-class edges are lost.

    R(o) >= 1596-k(57-k)-m >= 784-m

A zero entry requires an odd number of even transports among 55 choices. Each even transport covers only three pairs. Hence m is at most three times the number of even transports there. Summing over 3250 centres proves the stated bound.

## 5   Vertex refinement and numerical thresholds

Let D(o) count exceptional separated triples with a pair centred at o. Separation makes this pair unique. Write P(o) for copies through o. Each copy gives three angles there. Thus

    3P(o) >= 784 - m(o) - D(o)

If m(o) plus D(o) is at most 783 one centre suffices. If both vanish, at least 262 copies pass through o. With D and F both zero, local rounding gives at least 85150 copies, improving on the direct global rounding of 84934.

## 6   Evidence and limitations

The program generates every partition of 54 without ones in nondecreasing order. Choosing a smallest part and recursing with that lower limit proves coverage without duplication. Of 56224 partitions, 28177 trigger D. These count types and say nothing about frequencies in the graph. All bipartition sizes and exact triple counts are tabulated.

Lean checks the partition extremum, parity cost, a finite list inequality and global and local thresholds. Transport, Latin parity and graph counts use the revised Study 621 and Study 443.

## A   Neighbourhood bipartitions

Side size, within and across pairs, triples with one and three within pairs, residue and ceiling.

      k     r cross     one   three   mod  ceil
      0  1596     0       0   29260     0   532
      1  1540    56    1540   27720     1   514
      2  1486   110    3025   26235     1   496
      3  1434   162    4455   24805     0   478
      4  1384   212    5830   23430     1   462
      5  1336   260    7150   22110     1   446
      6  1290   306    8415   20845     0   430
      7  1246   350    9625   19635     1   416
      8  1204   392   10780   18480     1   402
      9  1164   432   11880   17380     0   388
     10  1126   470   12925   16335     1   376
     11  1090   506   13915   15345     1   364
     12  1056   540   14850   14410     0   352
     13  1024   572   15730   13530     1   342
     14   994   602   16555   12705     1   332
     15   966   630   17325   11935     0   322
     16   940   656   18040   11220     1   314
     17   916   680   18700   10560     1   306
     18   894   702   19305    9955     0   298
     19   874   722   19855    9405     1   292
     20   856   740   20350    8910     1   286
     21   840   756   20790    8470     0   280
     22   826   770   21175    8085     1   276
     23   814   782   21505    7755     1   272
     24   804   792   21780    7480     0   268
     25   796   800   22000    7260     1   266
     26   790   806   22165    7095     1   264
     27   786   810   22275    6985     0   262
     28   784   812   22330    6930     1   262
     29   784   812   22330    6930     1   262
     30   786   810   22275    6985     0   262
     31   790   806   22165    7095     1   264
     32   796   800   22000    7260     1   266
     33   804   792   21780    7480     0   268
     34   814   782   21505    7755     1   272
     35   826   770   21175    8085     1   276
     36   840   756   20790    8470     0   280
     37   856   740   20350    8910     1   286
     38   874   722   19855    9405     1   292
     39   894   702   19305    9955     0   298
     40   916   680   18700   10560     1   306
     41   940   656   18040   11220     1   314
     42   966   630   17325   11935     0   322
     43   994   602   16555   12705     1   332
     44  1024   572   15730   13530     1   342
     45  1056   540   14850   14410     0   352
     46  1090   506   13915   15345     1   364
     47  1126   470   12925   16335     1   376
     48  1164   432   11880   17380     0   388
     49  1204   392   10780   18480     1   402
     50  1246   350    9625   19635     1   416
     51  1290   306    8415   20845     0   430
     52  1336   260    7150   22110     1   446
     53  1384   212    5830   23430     1   462
     54  1434   162    4455   24805     0   478
     55  1486   110    3025   26235     1   496
     56  1540    56    1540   27720     1   514
     57  1596     0       0   29260     0   532

## B   Derangement partitions of 54

First example in multiplicity times length notation. Counts are partitions without permutation weights.

      t   e   D     count    example
      0   0   0      7280    16x3 1x6
      0   1   1      7298    18x3
      1   0   1      5480    1x2 15x3 1x7
      1   1   0      5465    1x2 16x3 1x4
      2   0   0      4084    2x2 14x3 1x8
      2   1   1      4098    2x2 15x3 1x5
      3   0   1      3054    3x2 16x3
      3   1   0      3041    3x2 14x3 1x6
      4   0   0      2250    4x2 14x3 1x4
      4   1   1      2260    4x2 13x3 1x7
      5   0   1      1666    5x2 13x3 1x5
      5   1   0      1657    5x2 12x3 1x8
      6   0   0      1215    6x2 12x3 1x6
      6   1   1      1223    6x2 14x3
      7   0   1       891    7x2 11x3 1x7
      7   1   0       884    7x2 12x3 1x4
      8   0   0       639    8x2 10x3 1x8
      8   1   1       645    8x2 11x3 1x5
      9   0   1       466    9x2 12x3
      9   1   0       461    9x2 10x3 1x6
     10   0   0       328    10x2 10x3 1x4
     10   1   1       332    10x2 9x3 1x7
     11   0   1       236    11x2 9x3 1x5
     11   1   0       232    11x2 8x3 1x8
     12   0   0       164    12x2 8x3 1x6
     12   1   1       167    12x2 10x3
     13   0   1       116    13x2 7x3 1x7
     13   1   0       114    13x2 8x3 1x4
     14   0   0        78    14x2 6x3 1x8
     14   1   1        80    14x2 7x3 1x5
     15   0   1        56    15x2 8x3
     15   1   0        54    15x2 6x3 1x6
     16   0   0        36    16x2 6x3 1x4
     16   1   1        37    16x2 5x3 1x7
     17   0   1        25    17x2 5x3 1x5
     17   1   0        24    17x2 4x3 1x8
     18   0   0        16    18x2 4x3 1x6
     18   1   1        17    18x2 6x3
     19   0   1        11    19x2 3x3 1x7
     19   1   0        10    19x2 4x3 1x4
     20   0   0         6    20x2 2x3 1x8
     20   1   1         7    20x2 3x3 1x5
     21   0   1         5    21x2 4x3
     21   1   0         4    21x2 2x3 1x6
     22   0   0         2    22x2 2x3 1x4
     22   1   1         3    22x2 1x3 1x7
     23   0   1         2    23x2 1x3 1x5
     23   1   0         1    23x2 1x8
     24   0   0         1    24x2 1x6
     24   1   1         1    24x2 2x3
     25   1   0         1    25x2 1x4
     27   0   1         1    27x2

