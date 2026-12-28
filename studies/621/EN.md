# A parity obstruction and a signed hexagon trace theorem

Zijia Zhang · 2026-12-28 · Working paper. Research, writing and formalization assisted by ChatGPT.

Revision 2. The specific zero-count partitions of Study 620 cannot be realized. We prove two independent results. Latin parity excludes the partitions. A trace modulo seventeen shows that every edge signing leaves a two-edge path with unbalanced hexagon signs.

Correction. The first version treated the six directed signs from one alternating triple as the complete edge product. Both triples are required. We withdraw that inference and give an independent proof of the partition obstruction in Section 3.

## 1   Which example is excluded

Let X be a simple graph with parameters (3250,57,0,1). Adjacent vertices have no common neighbour. Distinct nonadjacent vertices have a unique one called their centre. Let P count unlabelled induced Petersen copies. Fix a nonedge uv with centre o. Study 615 labels the remaining neighbours x(i),y(i) by their unique perfect matching.

Section 14 of Study 620 prescribes 55 branch permutations per array, each a single 56-cycle. Half the 3080 cell permutations are single 54-cycles and half consist of a transposition and a 52-cycle. Thus all branch transports are odd, and exactly half of the cell permutations are even.

The partitions specify more than aggregate totals. Their signs will give the contradiction. Changing partitions while keeping totals requires a fresh examination of the two sign conditions.

## 2   Two readings of transport

Order every neighbourhood. At a nonedge uv use the bijection from N(u) to N(v) fixing o and matching the remaining points. Uniqueness in reverse gives the inverse. Denote its sign by b(u,v), taking values plus and minus one.

For independent u,v,w the sign around the triangle is the product of the three b values. In the concurrent case delete the common fixed point to get the branch permutation of Study 614. Otherwise write w=w(a,b) for the centre of x(a),y(b) with distinct indices.

Traverse u,v,w,u. The letter o stays, reaches the centre of o and w, then returns. The letter x(a) goes to y(a), then x(a), then stays. The letter x(b) goes to y(b), stays there and returns. Every remaining x(i) goes through y(i) to some cell w(j,i) and then x(j). The residual action is the inverse cell permutation, of the same sign.

## 3   Parity of the even-cell count

Use the binary field here. Let S record negative signs of b with zero on edges and diagonal. Let A be adjacency and d the row sums of S. At a directed edge oi take D to be the sum of row i of S inside N(o), setting other entries to zero. Let C count odd concurrent transports modulo two at each nonedge uv. Write B for D plus its transpose.

Summing over the 55 concurrent choices and using the Latin square identity of Study 352 gives the following at nonedges. The latter equality uses the even parity of coordinate exchange at order 56.

    S(uv) = C(uv) + D(ou) + D(ov)
    C(uv) = (AS+SA)(uv) + D(uo) + D(vo)

There are 3135 further points adjacent to neither u nor v. In summing transport bits over them the fixed term occurs an odd number of times. From each row sum remove the other endpoint and its neighbourhood. The two deleted copies of S(uv) cancel.

    all = S(uv) + d(u) + d(v) + (AS+SA)(uv)

Subtract C to leave separated triples. Their number 3080 is even, so the odd and even counts have equal parity. For e the even-cell count, substitution gives

    e(uv) = C(uv) + B(ou) + B(ov) + d(u) + d(v)   mod 2

Add the three equations on a triangle in one neighbourhood. All B and d terms disappear and the first equation identifies the sum of three C entries with the concurrent transport bit. Thus if every e is even, all concurrent transports are even. This contradicts the 56-cycles of Section 1.

## 4   Counting hexagons exactly

Each cell w(a,b) determines the following hexagon. Conversely a hexagon through the designated path has a unique vertex w opposite o. The remaining four edges identify a and b. Equality of these indices would create a triangle.

    u, o, v, y(b), w(a,b), x(a), u

Give the host arbitrary edge signs and let n count negative hexagons at this angle. There are 3080 hexagons, giving the excess below. The matrix argument is independent of matchings.

    E = 3080-2n

## 5   Four steps without immediate reversal

Let S be the symmetric signed adjacency matrix with zeros on nonedges and the diagonal. Weight walks by products of signs. Write B(k) for the weighted walks of length k without immediate reversal. At length two remove 57 returns at each vertex. Subsequently the last reversing pair can be appended in 56 ways avoiding the previous edge, each with weight one.

    B(2) = S^2-57I
    B(k) = S B(k-1)-56B(k-2)       k >= 3
    F = B(4) = S^4-169S^2+3192I

Girth at least five gives zero diagonal for F. A four-step nonreversing walk on a nonedge completes its two-edge path to a hexagon. Meeting o internally would create a triangle or a quadrangle on one side. Hence the entry of F is E times the sign of the designated path.

## 6   Commutation forces one scalar

If E vanishes everywhere, F is supported on edges. Being a polynomial in S, it commutes with S. At a nonedge uv the unique common neighbour leaves one summand each when comparing SF and FS.

    S(u,o) F(o,v) = F(u,o) S(o,v)

Multiplying by the two edge signs shows that the ratio of F to S agrees on incident edges. Connectivity gives a single integer h with F=hS. Uniform pentagon signs or counts have not been presumed.

## 7   A trace obstruction modulo seventeen

Let t(k) be the trace of the kth power of S modulo seventeen. Order, absence of loops, degree and absence of triangles give initial values 3,0,1,0. Reducing h as well, the quartic implies

    t(k+4) = 16 t(k+2) + h t(k+1) + 4 t(k)  mod 17

For every integral square matrix M the trace of its seventeenth power agrees with its trace modulo seventeen. Expand as cyclic products with seventeen indices. Each nonconstant word has exactly seventeen rotations of equal weight. Constant words give diagonal entries raised to the seventeenth power, congruent to themselves. Apply this to M equal to S squared.

    t(34) = t(2) = 1

In order of h from zero to sixteen the recurrence instead gives

    7 14 0 9 12 10 16 3 9 9 3 16 10 12 9 0 14

One never occurs. This excludes every balanced signing independently of the exclusion in Section 3.

## 8   Implications for Petersen counts

In one array let p count Petersen copies through the nonedge uv. Study 443 adds p to the total cell transpositions to get 1540. Each unordered symbol pair supplies the centre of its two opposite arcs. Branch centres count toward p and cell centres toward a swap.

Let a be the cell swap total less the negative hexagon count n. Under any signing E=2(p+a) at each angle. Thus if a vanishes in every array, some p is positive. For the alternative correction using e, the all-odd hypothesis allows the same positivity conclusion by Section 3, since e cannot be identically 1540.

For instance replacing one 54-cycle by two cycles of length 27 preserves the counts at lengths two, three and five while reversing sign. This is only a partition example. The zero witness for the aggregate interface of Study 620 remains valid. The exclusion here requires additional sign information.

## 9   Independent computation and scope

The program first iterates over integers and reduces at the end. Independently it divides each monomial by the quartic in descending order and pairs the remainder with the initial traces. Appendix A covers all seventeen cases. Appendix B compares small primes by the same methods. Only seventeen is needed.

Lean 4.19.0 checks sign expansions, propagation of edge ratios, inconsistency given the trace recurrence and rotation congruence, and the array arithmetic. The text derives the permutations, matrices and rotation congruence from the graph. Dependencies are Studies 352, 441, 443, 614, 615 and 620.

## A   Reduction modulo 17    h = 0

Power, four reduced coefficients and resulting trace. Compare powers 2 and 34. Coefficients run from constant to cubic.

     k     a0      a1      a2      a3        tr
     0      1       0       0       0         3
     1      0       1       0       0         0
     2      0       0       1       0         1
     3      0       0       0       1         0
     4      4       0      16       0        11
     5      0       4       0      16         0
     6     13       0       5       0        10
     7      0      13       0       5         0
     8      3       0       8       0         0
     9      0       3       0       8         0
    10     15       0      12       0         6
    11      0      15       0      12         0
    12     14       0       3       0        11
    13      0      14       0       3         0
    14     12       0      11       0        13
    15      0      12       0      11         0
    16     10       0       1       0        14
    17      0      10       0       1         0
    18      4       0       9       0         4
    19      0       4       0       9         0
    20      2       0      12       0         1
    21      0       2       0      12         0
    22     14       0       7       0        15
    23      0      14       0       7         0
    24     11       0       7       0         6
    25      0      11       0       7         0
    26     11       0       4       0         3
    27      0      11       0       4         0
    28     16       0       7       0         4
    29      0      16       0       7         0
    30     11       0       9       0         8
    31      0      11       0       9         0
    32      2       0       2       0         8
    33      0       2       0       2         0
    34      8       0       0       0         7

## A   Reduction modulo 17    h = 1

Power, four reduced coefficients and resulting trace. Compare powers 2 and 34. Coefficients run from constant to cubic.

     k     a0      a1      a2      a3        tr
     0      1       0       0       0         3
     1      0       1       0       0         0
     2      0       0       1       0         1
     3      0       0       0       1         0
     4      4       1      16       0        11
     5      0       4       1      16         1
     6     13      16       5       1        10
     7      4      14      15       5        10
     8      3       9       9      15         1
     9      9       1      11       9         4
    10      2       1       9      11        15
    11     10      13       7       9         3
    12      2       2       4       7        10
    13     11       9      12       4        11
    14     16      15       5      12         2
    15     14      11       3       5        11
    16      3       2       6       3        15
    17     12       6      16       6         1
    18      7       1       0      16         4
    19     13       6       2       0         7
    20      0      13       6       2         6
    21      8       2      11       6         1
    22      7      14      13      11         0
    23     10       1       3      13        16
    24      1       6       5       3         8
    25     12       4       3       5         5
    26      3       0      16       3         8
    27     12       6      14      16        16
    28     13      11       7      14        12
    29      5      10      14       7        12
    30     11      12       3      14         2
    31      5       8      15       3        13
    32     12       8       5      15         7
    33      9      10      10       5         3
    34      3      14       5      10        14

## A   Reduction modulo 17    h = 2

Power, four reduced coefficients and resulting trace. Compare powers 2 and 34. Coefficients run from constant to cubic.

     k     a0      a1      a2      a3        tr
     0      1       0       0       0         3
     1      0       1       0       0         0
     2      0       0       1       0         1
     3      0       0       0       1         0
     4      4       2      16       0        11
     5      0       4       2      16         2
     6     13      15       5       2        10
     7      8       0      13       5         3
     8      3       1      12      13         4
     9      1      12       5      12         8
    10     14       8       0       5         8
    11      3       7       3       0        12
    12      0       3       7       3         7
    13     12       6       0       7         2
    14     11       9      16       0        15
    15      0      11       9      16         9
    16     13      15      12       9         0
    17      2      14       6      12        12
    18     14       9       2       6        10
    19      7       9       3       2         7
    20      8      11       7       3        14
    21     12      14       8       7        10
    22     11       9       7       8         6
    23     15      10       1       7        12
    24     11      12       3       1         2
    25      4      13      11       3         6
    26     12      10      10      11        12
    27     10       0      16      10        12
    28      6      13       7      16         8
    29     13       4      14       7         2
    30     11      10      14      14        13
    31      5       5      13      14        11
    32      5      16       8      13         6
    33      1      14       3       8         6
    34     15       0       6       3         0

## A   Reduction modulo 17    h = 3

Power, four reduced coefficients and resulting trace. Compare powers 2 and 34. Coefficients run from constant to cubic.

     k     a0      a1      a2      a3        tr
     0      1       0       0       0         3
     1      0       1       0       0         0
     2      0       0       1       0         1
     3      0       0       0       1         0
     4      4       3      16       0        11
     5      0       4       3      16         3
     6     13      14       5       3        10
     7     12       5      11       5        13
     8      3      10       0      11         9
     9     10       2      16       0        12
    10      0      10       2      16         2
    11     13      14      11       2        16
    12      8       2      12      11         2
    13     10       7       8      12         4
    14     14      12      12       8         3
    15     15       4       4      12        15
    16     14       0       9       4         0
    17     16       9      13       9        10
    18      2       9       0      13         6
    19      1       7      13       0        16
    20      0       1       7      13         7
    21      1       5       5       7         8
    22     11       5      15       5        14
    23      3       9       0      15         9
    24      9      14      11       0         4
    25      0       9      14      11        14
    26     10      16      15      14        11
    27      5       1       2      15         0
    28      9      16       3       2        13
    29      8      15      14       3         4
    30     12       0      12      14        14
    31      5       3       3      12         1
    32     14       7       8       3        16
    33     12       6       4       8         6
    34     15       2      15       4         9

## A   Reduction modulo 17    h = 4

Power, four reduced coefficients and resulting trace. Compare powers 2 and 34. Coefficients run from constant to cubic.

     k     a0      a1      a2      a3        tr
     0      1       0       0       0         3
     1      0       1       0       0         0
     2      0       0       1       0         1
     3      0       0       0       1         0
     4      4       4      16       0        11
     5      0       4       4      16         4
     6     13      13       5       4        10
     7     16      12       9       5         6
     8      3       2       7       9        16
     9      2       5      10       7        16
    10     11      13      15      10        14
    11      6       0       3      15         4
    12      9      15       2       3        12
    13     12       4      12       2        14
    14      8       3       2      12         9
    15     14       5       8       2        16
    16      8       5       3       8        10
    17     15       6      14       3         8
    18     12      10       3      14         5
    19      5       0      13       3        11
    20     12       0      14      13        16
    21      1      13       4      14         7
    22      5       6      16       4        14
    23     16       4       2      16        16
    24     13      12       5       2        10
    25      8       4      10       5         0
    26      3      11      16      10         8
    27      6       9       1      16         2
    28     13       2      10       1        15
    29      4       0       1      10        13
    30      6      10       7       1         8
    31      4      10       9       7         4
    32     11      15       3       9         2
    33      2      13       6       3        12
    34     12      14      10       6        12

## A   Reduction modulo 17    h = 5

Power, four reduced coefficients and resulting trace. Compare powers 2 and 34. Coefficients run from constant to cubic.

     k     a0      a1      a2      a3        tr
     0      1       0       0       0         3
     1      0       1       0       0         0
     2      0       0       1       0         1
     3      0       0       0       1         0
     4      4       5      16       0        11
     5      0       4       5      16         5
     6     13      12       5       5        10
     7      3       4       7       5        16
     8      3      11      16       7         8
     9     11       4       4      16         3
    10     13       6       5       4        10
    11     16      16       2       5        16
    12      3       7      11       2         3
    13      8      13       5      11        12
    14     10      12       2       5        15
    15      3       1       7       2        16
    16      8      13      16       7         6
    17     11       9       6      16         5
    18     13       6      10       6        15
    19      7       9       0      10         4
    20      6       6      16       0         0
    21      0       6       6      16         6
    22     13      12       7       6        12
    23      7       9       6       7        10
    24     11       8       2       6         1
    25      7       7       2       2         6
    26      8       0       5       2        12
    27      8       1      15       5         5
    28      3      16      13      15         5
    29      9      10       1      13        11
    30      1       6      14       1         0
    31      4       6       5      14         0
    32      5       6       9       5         7
    33      3      13       1       9        10
    34      2      14       4       1        10

## A   Reduction modulo 17    h = 6

Power, four reduced coefficients and resulting trace. Compare powers 2 and 34. Coefficients run from constant to cubic.

     k     a0      a1      a2      a3        tr
     0      1       0       0       0         3
     1      0       1       0       0         0
     2      0       0       1       0         1
     3      0       0       0       1         0
     4      4       6      16       0        11
     5      0       4       6      16         6
     6     13      11       5       6        10
     7      7      15       5       5         9
     8      3       3      10       5         2
     9      3      16      15      10         7
    10      6      12       6      15         7
    11      9      11      14       6         7
    12      7      11       5      14         9
    13      5       6      14       5        12
    14      3       1       1      14        10
    15      5       2       4       1         2
    16      4      11       1       4        13
    17     16      11       7       1         4
    18      4       5      10       7         5
    19     11      12      15      10        14
    20      6       3       2      15         3
    21      9      11       5       2        15
    22      8       4       9       5        16
    23      3       4      16       9         8
    24      2       6      12      16         1
    25     13      13       7      12        12
    26     14       0       1       7         9
    27     11       5      10       1         9
    28      4       0       4      10        16
    29      6      13       7       4         8
    30     16      13       9       7         6
    31     11       7       6       9         5
    32      2      14      15       6         4
    33      7       4       8      15        12
    34      9      12       6       8        16

## A   Reduction modulo 17    h = 7

Power, four reduced coefficients and resulting trace. Compare powers 2 and 34. Coefficients run from constant to cubic.

     k     a0      a1      a2      a3        tr
     0      1       0       0       0         3
     1      0       1       0       0         0
     2      0       0       1       0         1
     3      0       0       0       1         0
     4      4       7      16       0        11
     5      0       4       7      16         7
     6     13      10       5       7        10
     7     11      11       3       5         2
     8      3      12       6       3        15
     9     12       7       9       6        11
    10      7       3       1       9         5
    11      2       2      11       1         0
    12      4       9       1      11        13
    13     10      13      15       1        11
    14      4       0      12      15         7
    15      9       7       2      12        12
    16     14       8      12       2         3
    17      8      11       6      12        13
    18     14       7      16       6         7
    19      7       5       1      16         5
    20     13       0       6       1        11
    21      4       3      16       6        11
    22      7      12      14      16         1
    23     13       0      13      14         1
    24      5       9       3      13         1
    25      1      11      13       3        16
    26     12       5       8      13        10
    27      1       1       9       8        12
    28     15       6      10       9         4
    29      2      10      14      10         3
    30      6       4       0      14         1
    31      5       2       7       0         5
    32      0       5       2       7         2
    33     11      15      15       2        14
    34      8       8      13      15         3

## A   Reduction modulo 17    h = 8

Power, four reduced coefficients and resulting trace. Compare powers 2 and 34. Coefficients run from constant to cubic.

     k     a0      a1      a2      a3        tr
     0      1       0       0       0         3
     1      0       1       0       0         0
     2      0       0       1       0         1
     3      0       0       0       1         0
     4      4       8      16       0        11
     5      0       4       8      16         8
     6     13       9       5       8        10
     7     15       9       1       5        12
     8      3       4       4       1        13
     9      4      11       3       4        15
    10     16       2       7       3         4
    11     12       6      16       7         1
    12     11       0      16      16        15
    13     13       3       1      16         6
    14     13       5       4       1         9
    15      4       4       4       4        16
    16     16       2       0       4        14
    17     16      14      15       0        12
    18      0      16      14      15        14
    19      9       1       1      14        11
    20      5       2       4       1         2
    21      4      13       1       4        13
    22     16       2       9       1         6
    23      4       7       1       9        13
    24      2       8      15       1         4
    25      4      10       7      15         2
    26      9       5      12       7         5
    27     11      14      15      12        14
    28     14       5       2      15        10
    29      9      15       7       2         0
    30      8       8      13       7         3
    31     11      13       1      13         0
    32      1      13       0       1         3
    33      4       9      12       0         7
    34      0       4       9      12         9

## A   Reduction modulo 17    h = 9

Power, four reduced coefficients and resulting trace. Compare powers 2 and 34. Coefficients run from constant to cubic.

     k     a0      a1      a2      a3        tr
     0      1       0       0       0         3
     1      0       1       0       0         0
     2      0       0       1       0         1
     3      0       0       0       1         0
     4      4       9      16       0        11
     5      0       4       9      16         9
     6     13       8       5       9        10
     7      2       9      16       5         5
     8      3      13       4      16        13
     9     13      11      14       4         2
    10     16      15       7      14         4
    11      5       6       1       7        16
    12     11       0      16       1        15
    13      4       3      16      16        11
    14     13      12       4      16         9
    15     13       4      13       4         1
    16     16      15       0      13        14
    17      1      14       2       0         5
    18      0       1      14       2        14
    19      8       1      16      14         6
    20      5      15       4      16         2
    21     13      13      16       4         4
    22     16      15       9      16         6
    23     13       7      16       9         4
    24      2       9      15      16         4
    25     13      10      10      15        15
    26      9      12      12      10         5
    27      6      14       2      12         3
    28     14      12       2       2        10
    29      8      15      10       2         0
    30      8       9      13      10         3
    31      6      13      16      13         0
    32      1       4       0      16         3
    33     13       9       5       0        10
    34      0      13       9       5         9

## A   Reduction modulo 17    h = 10

Power, four reduced coefficients and resulting trace. Compare powers 2 and 34. Coefficients run from constant to cubic.

     k     a0      a1      a2      a3        tr
     0      1       0       0       0         3
     1      0       1       0       0         0
     2      0       0       1       0         1
     3      0       0       0       1         0
     4      4      10      16       0        11
     5      0       4      10      16        10
     6     13       7       5      10        10
     7      6      11      14       5        15
     8      3       5       6      14        15
     9      5       7       8       6         6
    10      7      14       1       8         5
    11     15       2       6       1         0
    12      4       8       1       6        13
    13      7      13       2       1         6
    14      4       0      12       2         7
    15      8       7      15      12         5
    16     14       9      12      15         3
    17      9      11      11      12         4
    18     14      10      16      11         7
    19     10       5      16      16        12
    20     13       0       6      16        11
    21     13       3       1       6         6
    22      7       5      14       1         1
    23      4       0       4      14        16
    24      5       8       3       4         1
    25     16      11       4       3         1
    26     12      12       8       4        10
    27     16       1       8       8         5
    28     15      11      10       8         4
    29     15      10       3      10        14
    30      6      13       0       3         1
    31     12       2      10       0        12
    32      0      12       2      10         2
    33      6      15       2       2         3
    34      8       9      13       2         3

## A   Reduction modulo 17    h = 11

Power, four reduced coefficients and resulting trace. Compare powers 2 and 34. Coefficients run from constant to cubic.

     k     a0      a1      a2      a3        tr
     0      1       0       0       0         3
     1      0       1       0       0         0
     2      0       0       1       0         1
     3      0       0       0       1         0
     4      4      11      16       0        11
     5      0       4      11      16        11
     6     13       6       5      11        10
     7     10      15      12       5         8
     8      3      14      10      12         2
     9     14      16       2      10        10
    10      6       5       6       2         7
    11      8      11       3       6        10
    12      7       6       5       3         9
    13     12       6       3       5         5
    14      3      16       1       3        10
    15     12       2      13       1        15
    16      4       6       1      13        13
    17      1      11      10       1        13
    18      4      12      10      10         5
    19      6      12       2      10         3
    20      6      14       2       2         3
    21      8      11      12       2         2
    22      8      13       9      12        16
    23     14       4       1       9         9
    24      2      11      12       1         1
    25      4      13      10      12         5
    26     14       0       1      10         9
    27      6       5       7       1         8
    28      4       0       4       7        16
    29     11      13      10       4         9
    30     16       4       9      10         6
    31      6       7      11       9        12
    32      2       3      15      11         4
    33     10       4       9      15         5
    34      9       5       6       9        16

## A   Reduction modulo 17    h = 12

Power, four reduced coefficients and resulting trace. Compare powers 2 and 34. Coefficients run from constant to cubic.

     k     a0      a1      a2      a3        tr
     0      1       0       0       0         3
     1      0       1       0       0         0
     2      0       0       1       0         1
     3      0       0       0       1         0
     4      4      12      16       0        11
     5      0       4      12      16        12
     6     13       5       5      12        10
     7     14       4      10       5         1
     8      3       6      16      10         8
     9      6       4      13      16        14
    10     13      11       5      13        10
    11      1      16      15       5         1
    12      3      10      11      15         3
    13      9      13      12      11         5
    14     10       5       2      12        15
    15     14       1      10       2         1
    16      8       4      16      10         6
    17      6       9      11      16        12
    18     13      11      10      11        15
    19     10       9       0      10        13
    20      6      11      16       0         0
    21      0       6      11      16        11
    22     13       5       7      11        12
    23     10       9      11       7         7
    24     11       9       2      11         1
    25     10       7      15       2        11
    26      8       0       5      15        12
    27      9       1       2       5        12
    28      3       1      13       2         5
    29      8      10      16      13         6
    30      1      11      14      16         0
    31     13       6      12      14         0
    32      5      11       9      12         7
    33     14      13      16       9         7
    34      2       3       4      16        10

## A   Reduction modulo 17    h = 13

Power, four reduced coefficients and resulting trace. Compare powers 2 and 34. Coefficients run from constant to cubic.

     k     a0      a1      a2      a3        tr
     0      1       0       0       0         3
     1      0       1       0       0         0
     2      0       0       1       0         1
     3      0       0       0       1         0
     4      4      13      16       0        11
     5      0       4      13      16        13
     6     13       4       5      13        10
     7      1      12       8       5        11
     8      3      15       7       8        16
     9     15       5       7       7         1
    10     11       4      15       7        14
    11     11       0      14      15        13
    12      9       2       2      14        12
    13      5       4       5       2         3
    14      8      14       2       5         9
    15      3       5       9       2         1
    16      8      12       3       9        10
    17      2       6       3       3         9
    18     12       7       3       3         5
    19     12       0       4       3         6
    20     12       0      14       4        16
    21     16      13      13      14        10
    22      5      11      16      13        14
    23      1       4      15      16         1
    24     13       5       5      15        10
    25      9       4       7       5         0
    26      3       6      16       7         8
    27     11       9      16      16        15
    28     13      15      10      16        15
    29     13       0      16      10         4
    30      6       7       7      16         8
    31     13      10       8       7        13
    32     11       2       3       8         2
    33     15      13      11       3         5
    34     12       3      10      11        12

## A   Reduction modulo 17    h = 14

Power, four reduced coefficients and resulting trace. Compare powers 2 and 34. Coefficients run from constant to cubic.

     k     a0      a1      a2      a3        tr
     0      1       0       0       0         3
     1      0       1       0       0         0
     2      0       0       1       0         1
     3      0       0       0       1         0
     4      4      14      16       0        11
     5      0       4      14      16        14
     6     13       3       5      14        10
     7      5       5       6       5         4
     8      3       7       0       6         9
     9      7       2       1       0         5
    10      0       7       2       1         2
    11      4      14       6       2         1
    12      8      15      12       6         2
    13      7       7       9      12        13
    14     14       5      12       9         3
    15      2       4      13      12         2
    16     14       0       9      13         0
    17      1       9       4       9         7
    18      2       8       0       4         6
    19     16       7       4       0         1
    20      0      16       7       4         7
    21     16       5      12       7         9
    22     11      12      15      12        14
    23     14       9       0      15         8
    24      9       3      11       0         4
    25      0       9       3      11         3
    26     10       1      15       3        11
    27     12       1      15      15         0
    28      9       1       3      15        13
    29      9      15       3       3        13
    30     12       0      12       3        14
    31     12       3      14      12        16
    32     14      10       8      14        16
    33      5       6      13       8        11
    34     15      15      15      13         9

## A   Reduction modulo 17    h = 15

Power, four reduced coefficients and resulting trace. Compare powers 2 and 34. Coefficients run from constant to cubic.

     k     a0      a1      a2      a3        tr
     0      1       0       0       0         3
     1      0       1       0       0         0
     2      0       0       1       0         1
     3      0       0       0       1         0
     4      4      15      16       0        11
     5      0       4      15      16        15
     6     13       2       5      15        10
     7      9       0       4       5        14
     8      3      16      12       4         4
     9     16      12      12      12         9
    10     14       9       0      12         8
    11     14       7      14       0         5
    12      0      14       7      14         7
    13      5       6       0       7        15
    14     11       8      16       0        15
    15      0      11       8      16         8
    16     13       2      12       8         0
    17     15      14      11      12         5
    18     14       8       2      11        10
    19     10       9      14       2        10
    20      8       6       7      14        14
    21      5      14       9       7         7
    22     11       8       7       9         6
    23      2      10      16       7         5
    24     11       5       3      16         2
    25     13      13       6       3        11
    26     12       7      10       6        12
    27      7       0       1      10         5
    28      6       4       7       1         8
    29      4       4       3       7        15
    30     11       7      14       3        13
    31     12       5       4      14         6
    32      5       1       8       4         6
    33     16      14      14       8        11
    34     15       0       6      14         0

## A   Reduction modulo 17    h = 16

Power, four reduced coefficients and resulting trace. Compare powers 2 and 34. Coefficients run from constant to cubic.

     k     a0      a1      a2      a3        tr
     0      1       0       0       0         3
     1      0       1       0       0         0
     2      0       0       1       0         1
     3      0       0       0       1         0
     4      4      16      16       0        11
     5      0       4      16      16        16
     6     13       1       5      16        10
     7     13      14       2       5         7
     8      3       8       9       2         1
     9      8       1       6       9        13
    10      2      16       9       6        15
    11      7      13      10       9        14
    12      2      15       4      10        10
    13      6       9       5       4         6
    14     16       2       5       5         2
    15      3      11      14       5         6
    16      3      15       6      14        15
    17      5       6       1       6        16
    18      7      16       0       1         4
    19      4       6      15       0        10
    20      0       4       6      15         6
    21      9       2       6       6        16
    22      7       3      13       6         0
    23      7       1      14      13         1
    24      1      11       5      14         8
    25      5       4      14       5        12
    26      3       0      16      14         8
    27      5       6       3      16         1
    28     13       6       7       3        12
    29     12      10       3       7         5
    30     11       5       3       3         2
    31     12       8       2       3         4
    32     12       9       5       2         7
    33      8      10       7       5        14
    34      3       3       5       7        14

## B   Checks with other primes

Count survivors for trace at twice the prime and then both tests. The last column shows the first five joint survivors or all when unrestricted.

     p     2p       p and 2p        sample
     3       3           3           all
     5       5           5           all
     7       3           1           [0]
    11       5           3           [0, 1, 10]
    13      13          13           all
    17       0           0           []
    19      19          19           all
    23       2           0           []
    29       2           2           [12, 17]
    31       5           3           [0, 5, 26]
    37       4           2           [14, 23]
    41       5           3           [0, 10, 31]
    43       4           2           [14, 29]
    47       3           3           [0, 16, 31]
    53       3           3           [0, 1, 52]
    59       0           0           []
    61       0           0           []
    67       2           2           [3, 64]
    71       2           2           [29, 42]
    73       3           3           [0, 24, 49]
    79       3           3           [0, 28, 51]
    83       5           3           [0, 41, 42]
    89       1           1           [0]
    97       5           5           [0, 33, 44, 53, 64]

