# Binary rank and all edge relations of the matching map

Zijia Zhang · 2026-12-28 · Working paper. Research, writing and formalization assisted by ChatGPT.

In a graph with parameters (3250,57,0,1) form M with a column of 56 matching edges for each nonedge. We prove its binary rank is exactly 91104 and describe every row relation by a vector on 3250 vertices. The full real row rank of Study 633 does not carry over.

## 1   Adjacency product for a row relation

Work over the binary field. Represent an edge set by a symmetric zero-diagonal matrix Y vanishing on nonedges. Let A denote adjacency. At a nonedge ij the entry of AYA traverses three-step walks from i to j and reads Y on the middle step.

Nonadjacent endpoints prevent reversal and the triangle prohibition excludes the common neighbour. The middle edges are exactly the matching. The diagonal vanishes since Y is alternating. Thus a row sum vanishes exactly when AYA is supported on host edges.

## 2   Rigidity of supported columns

Write W for nonadjacency on distinct pairs, so WA vanishes. In a row relation column i of AYA is zero outside N(i) and killed by W. On N(i) the restriction of W is all ones plus identity by the absence of triangles.

If the column sum is s, each restricted equation sets the corresponding entry equal to s. Each column is zero or the corresponding column of A. Symmetry forces identical choices at adjacent vertices. Connectivity gives a bit t with

    A Y A = t A

## 3   Parametrization of all solutions

Let d be the degree parity vector of Y. At a host edge uv a three-step walk without reversals would give a quadrangle. A reversal occurs in the first or last two steps. Only the walk alternating on uv is counted in both groups, so inclusion-exclusion yields

    (AYA)(uv) = d(u) + d(v) + Y(uv)
    Y = tA + diag(d) A + A diag(d)

Taking row sums and using the odd degree cancels one copy of d on each side. Thus Ad is constant t. Conversely start with any such d and construct Y by the formula. Its row sums are precisely d.

Multiply the construction on both sides by A. Its square is A plus J and cube is A. The two copies of A times the diagonal times A cancel. The other two corrections both equal tJ and cancel again. This proves sufficiency.

## 4   Dimensions and generators

The image of W equals the kernel of A. One inclusion follows from AW zero. If Av vanishes then summing entries makes v even, so Wv equals v. Study 628 gives rank 1520 for W. The constant one vector is fixed by A, so the space with constant Ad has dimension 1521.

The degree vector recovers d from Y, so the parametrization is injective. Take a column basis of W, form its cuts and add the full edge set to obtain a basis of relations.

    rank M = 92625-1521 = 91104
    dim ker M = 5187000-91104 = 5095896

## 5   Which edge sets have a preimage

An edge set g is in the image of M exactly when orthogonal to all row relations. The full edge vector requires even size. Orthogonality to the cut of d means that the odd-degree indicator of g is orthogonal to d, since edges with two selected endpoints contribute twice.

The exact conditions are even size and a degree parity vector in the image of A, by symmetry and finite-dimensional orthogonality. In particular every even-degree subgraph of even size has a nonedge preimage. Origin from genuine exceptional triples remains a separate issue.

## 6   Reproducibility

On degree-three and degree-seven Moore graphs the program separately eliminates row and column masks. It checks all cuts from W against every matching, giving ranks 10 and 146. Lean checks column constancy, edge inclusion-exclusion, parameter row sums and dimension arithmetic. The support argument and linear equivalences are in the text.

## A   Generators    d = 3

Last row is the full edge vector. Weight, degree parity mask and prefix rank.

      i    wt        degree    rank
      0     6              7e    1
      1     6             19d    2
      2     6             2ab    3
      3     6             347    4
      4     6             1e3    4
      5     6             2d5    4
      6     6             339    4
      7     6             336    4
      8     6             2da    4
      9     6             1ec    4
     10    15             3ff    5

## B   Row elimination    d = 3

Recompute every prefix rank and deficiency using row masks.

      x   y rows rank  loss
      0   7    1    1     0
      0   8    2    2     0
      0   9    3    3     0
      1   5    4    4     0
      1   6    5    5     0
      1   9    6    6     0
      2   4    7    6     1
      2   6    8    7     1
      2   8    9    8     1
      3   4   10    8     2
      3   5   11    8     3
      3   7   12    8     4
      4   9   13    9     4
      5   8   14   10     4
      6   7   15   10     5

## A   Generators    d = 7

Last row is the full edge vector. Weight, degree parity mask and prefix rank.

      i    wt        degree    rank
      0    42   3def7bdffffec    1
      1    42   3bdef7bfffff8    2
      2    42   37bdef7fffff1    3
      3    42   2f7bdefffffe3    4
      4    42   1ef7bdfffffe6    5
      5    42   1f7df7dfffd9f    6
      6    42   3cfbefbffff1f    7
      7    42   3be7df7fffe3f    8
      8    42   37df3effffc7f    9
      9    42   2fbef9ffffcdf   10
     10    42   2fd7efdffb3ff   11
     11    42   1fbf5fbffe3ff   12
     12    42   3d7ebf7ffc7ff   13
     13    42   3afdfafff8fff   14
     14    42   37ebf5fff9bff   15
     15    42   36fedfdf67fff   16
     16    42   2fedbfbfc7fff   17
     17    42   1fdbfb7f8ffff   18
     18    42   3db7f6ff1ffff   19
     19    42   3b7f6dff37fff   20
     20    42   3bbbbfccfffff   21
     21    42   3777fbb8fffff   22
     22    42   2eff7771fffff   23
     23    42   1feeeee3fffff   24
     24    42   3ddddde6fffff   24
     25    42   3ffffe5ef7bde   25
     26    42   3ffffcbdef7bd   25
     27    42   3ffffd5bdef7b   25
     28    42   3ffffe97bdef7   25
     29    42   3ffffd2f7bdef   25
     30    42   3fffcbfddddfe   26
     31    42   3fff97fbbbfdd   26
     32    42   3fffabf77fbbb   26
     33    42   3fffd3eff7777   26
     34    42   3fffa7feeeeef   26
     35    42   3ff97ffb7f6fe   27
     36    42   3ff2fff7f6dfd   27
     37    42   3ff57fefedfdb   27
     38    42   3ffa7ffedbfb7   27
     39    42   3ff4fffdbfb6f   27
     40    42   3f2ffff7ebf7e   28
     41    42   3e5fffefdfafd   28
     42    42   3eaffffebf5fb   28
     43    42   3f4ffffd7efd7   28
     44    42   3e9ffffbf5faf   28
     45    42   25ffffefbefbe   28
     46    42    bfffffe7df7d   28
     47    42   15fffffdf3efb   28
     48    42   29fffffbef9f7   28
     49    42   13fffff7df7cf   28
     50   175   3ffffffffffff   29

## B   Row elimination    d = 7

Recompute every prefix rank and deficiency using row masks.

      x   y rows rank  loss
      0   1    1    1     0
      0   4    2    2     0
      0  25    3    3     0
      0  30    4    4     0
      0  35    5    5     0
      0  40    6    6     0
      0  45    7    7     0
      1   2    8    8     0
      1  26    9    9     0
      1  31   10   10     0
      1  36   11   11     0
      1  41   12   12     0
      1  46   13   13     0
      2   3   14   14     0
      2  27   15   15     0
      2  32   16   16     0
      2  37   17   17     0
      2  42   18   18     0
      2  47   19   19     0
      3   4   20   20     0
      3  28   21   21     0
      3  33   22   22     0
      3  38   23   23     0
      3  43   24   24     0
      3  48   25   25     0
      4  29   26   26     0
      4  34   27   27     0
      4  39   28   28     0
      4  44   29   29     0
      4  49   30   30     0
      5   6   31   31     0
      5   9   32   32     0
      5  25   33   33     0
      5  31   34   34     0
      5  37   35   35     0
      5  43   36   36     0
      5  49   37   37     0
      6   7   38   38     0
      6  26   39   39     0
      6  32   40   40     0
      6  38   41   41     0
      6  44   42   42     0
      6  45   43   43     0
      7   8   44   44     0
      7  27   45   45     0
      7  33   46   46     0
      7  39   47   47     0
      7  40   48   48     0
      7  46   49   49     0
      8   9   50   50     0
      8  28   51   51     0
      8  34   52   52     0
      8  35   53   53     0
      8  41   54   54     0
      8  47   55   55     0
      9  29   56   56     0
      9  30   57   57     0
      9  36   58   58     0
      9  42   59   59     0
      9  48   60   59     1
     10  11   61   60     1
     10  14   62   61     1
     10  25   63   62     1
     10  32   64   63     1
     10  39   65   64     1
     10  41   66   65     1
     10  48   67   66     1
     11  12   68   67     1
     11  26   69   68     1
     11  33   70   69     1
     11  35   71   70     1
     11  42   72   71     1
     11  49   73   72     1
     12  13   74   73     1
     12  27   75   74     1
     12  34   76   75     1
     12  36   77   76     1
     12  43   78   77     1
     12  45   79   78     1
     13  14   80   79     1
     13  28   81   80     1
     13  30   82   81     1
     13  37   83   82     1
     13  44   84   83     1
     13  46   85   84     1
     14  29   86   85     1
     14  31   87   86     1
     14  38   88   87     1
     14  40   89   88     1
     14  47   90   88     2
     15  16   91   89     2
     15  19   92   90     2
     15  25   93   91     2
     15  33   94   92     2
     15  36   95   93     2
     15  44   96   94     2
     15  47   97   95     2
     16  17   98   96     2
     16  26   99   97     2
     16  34  100   98     2
     16  37  101   99     2
     16  40  102  100     2
     16  48  103  101     2
     17  18  104  102     2
     17  27  105  103     2
     17  30  106  104     2
     17  38  107  105     2
     17  41  108  106     2
     17  49  109  107     2
     18  19  110  108     2
     18  28  111  109     2
     18  31  112  110     2
     18  39  113  111     2
     18  42  114  112     2
     18  45  115  113     2
     19  29  116  114     2
     19  32  117  115     2
     19  35  118  116     2
     19  43  119  117     2
     19  46  120  117     3
     20  21  121  118     3
     20  24  122  119     3
     20  25  123  120     3
     20  34  124  121     3
     20  38  125  122     3
     20  42  126  123     3
     20  46  127  124     3
     21  22  128  125     3
     21  26  129  126     3
     21  30  130  127     3
     21  39  131  128     3
     21  43  132  129     3
     21  47  133  130     3
     22  23  134  131     3
     22  27  135  132     3
     22  31  136  133     3
     22  35  137  134     3
     22  44  138  135     3
     22  48  139  136     3
     23  24  140  137     3
     23  28  141  138     3
     23  32  142  139     3
     23  36  143  140     3
     23  40  144  141     3
     23  49  145  142     3
     24  29  146  142     4
     24  33  147  142     5
     24  37  148  142     6
     24  41  149  142     7
     24  45  150  142     8
     25  27  151  143     8
     25  28  152  143     9
     26  28  153  143    10
     26  29  154  143    11
     27  29  155  143    12
     30  32  156  144    12
     30  33  157  144    13
     31  33  158  144    14
     31  34  159  144    15
     32  34  160  144    16
     35  37  161  145    16
     35  38  162  145    17
     36  38  163  145    18
     36  39  164  145    19
     37  39  165  145    20
     40  42  166  146    20
     40  43  167  146    21
     41  43  168  146    22
     41  44  169  146    23
     42  44  170  146    24
     45  47  171  146    25
     45  48  172  146    26
     46  48  173  146    27
     46  49  174  146    28
     47  49  175  146    29

