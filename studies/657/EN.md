# Real conservation and local recovery when even counts are even

Zijia Zhang · 2026-12-29 · Working paper. Research, writing and formalization assisted by ChatGPT.

Suppose every even transport count e is even. If d tables have nonzero corrections and m have odd corrections, their endpoint union contains at most d vertices. Excluding at most the floor of m divided by three additional centers recovers pointwise moment bounds. In particular d at most six forces at least 85 Petersen copies.

## 1   Agreement of real weights at the two ends

The host is a hypothetical degree-57 Moore graph of diameter two. Let p count copies per nonedge and T count separated transpositions. The correction is T minus e. Since p plus T equals 1540,

    delta = 1540-e-p

On a host edge xy sum over nonedges from x to other neighbors of y. Study 653 makes the sum of the first two terms invariant under interchanging x,y. The p sum is twice the number of copies on xy because the common center y must lie in such a copy. Thus corrections obey the same conservation.

    F(xy) = sum_{z in N(y) except x} delta(xz) = F(yx)

## 2   Why endpoints cost at most one per table

Group all nonzero corrections by center y into a weighted simple graph on its neighborhood. Let d(y) count edges, l(y) vertices of nonzero weighted degree, and n(y) incident vertices with zero weighted degree. The last class needs at least two incident edges even for signed weights.

    l(y)+2n(y) <= 2d(y)       n(y)+[l(y)>0] <= d(y)

Let B contain all host vertices incident to some nonzero F edge. Agreement at the two ends identifies its size with the sum of these indicators. Every correction endpoint outside B contributes to some n(y). Writing a for all distinct correction endpoints gives

    a <= size(B) + sum n(y) <= sum d(y) = d

This argument applies to any real nonedge weights satisfying the same conservation.

## 3   Identifying centers to omit

Since e is even throughout, odd corrections are exactly odd copy multiplicities. A copy contributes the edges of a triangle at each of its centers, so odd-correction angle degrees are even. Each nonempty center needs at least three odd corrections. Let c count these centers. Then three times c is at most m.

Let S be the union of copy vertices and nonzero correction endpoints, of size s at least 57 by Study 639. Remove all correction endpoints and the indicated centers. At least s minus a minus c vertices remain. Each such v lies in a copy and satisfies two parity conditions.

    p(vu) even for every nonneighbor u
    p(ij) even for every pair of different neighbors i,j of v

## 4   Why local conditions suffice

At an edge vx through v the rectangle columns of Study 641 use the first multiplicities and the rows the second. Both are even and each used edge has multiplicity at least four. Each side has at least three labels, since a fixed pair would prevent repetition on the opposite side, contrary to parity.

Leaf repetition needs the first condition and even incidence t the second. Thus the four-direction pairing of Study 642 and the eightfold bound still apply. No parity elsewhere is needed. Minimum remote degree three uses just the first condition since each remote pair with v occurs at least twice.

The correction row at v vanishes. The enlarged-support argument of Study 654 applies, giving t at least 18 through size 60, at least 16 through size 122 and at least eight thereafter. Omitted vertices are unpriced.

## 5   Combination and examples

Using positive parts and putting b equal to a plus c, minimization over support intervals gives

    10P >= min {18(57-b)_+, 16(61-b)_+}      b <= d+floor(m/3)

For d at most four we have b at most five and P at least 90. For d at most six we have b at most eight and P at least 85. Known overlaps between centers and endpoints can be subtracted only once. With no odd corrections the pricing of Study 654 is recovered.

## 6   Checks and dependencies

Lean checks integer accounting of weighted endpoints, center costs, local multiplicity and case pricing. The program recalculates prices by endpoint and center counts. Conservation and sufficiency of the two local parities are proved here.

## When all nonzero corrections are odd

Odd count bounds the endpoint count. Centers are counted separately.

       m      c     a+c   P floor
       0      0       0       98
       4      1       5       90
       6      1       7       87
       6      2       8       85
       8      1       9       84
       8      2      10       82
      10      1      11       80
      10      2      12       79
      10      3      13       77
      12      1      13       77
      12      2      14       76
      12      3      15       74
      12      4      16       72
      14      1      15       74
      14      2      16       72
      14      3      17       71
      14      4      18       69
      16      1      17       71
      16      2      18       69
      16      3      19       68
      16      4      20       66
      16      5      21       64
      18      1      19       68
      18      2      20       66
      18      3      21       64
      18      4      22       63
      18      5      23       61
      18      6      24       60
      20      1      21       64
      20      2      22       63
      20      3      23       61
      20      4      24       60
      20      5      25       58
      20      6      26       56
      22      1      23       61
      22      2      24       60
      22      3      25       58
      22      4      26       56
      22      5      27       54
      22      6      28       53
      22      7      29       51
      24      1      25       58
      24      2      26       56
      24      3      27       54
      24      4      28       53
      24      5      29       51
      24      6      30       49
      24      7      31       47
      24      8      32       45
      26      1      27       54
      26      2      28       53
      26      3      29       51
      26      4      30       49
      26      5      31       47
      26      6      32       45
      26      7      33       44
      26      8      34       42
      28      1      29       51
      28      2      30       49
      28      3      31       47
      28      4      32       45
      28      5      33       44
      28      6      34       42
      28      7      35       40
      28      8      36       38
      28      9      37       36
      30      1      31       47
      30      2      32       45
      30      3      33       44
      30      4      34       42
      30      5      35       40
      30      6      36       38
      30      7      37       36
      30      8      38       35
      30      9      39       33
      30     10      40       31

## Endpoint costs with even corrections

Vary the number of affected centers at a fixed total endpoint count.

       a   c=0   c=1   c=2   c=4
       4    92    90    88    85
       6    88    87    85    82
       8    85    84    82    79
      10    82    80    79    76
      12    79    77    76    72
      14    76    74    72    69
      16    72    71    69    66
      18    69    68    66    63
      20    66    64    63    60
      22    63    61    60    56
      24    60    58    56    53
      26    56    54    53    49
      28    53    51    49    45
      30    49    47    45    42
      32    45    44    42    38
      34    42    40    38    35
      36    38    36    35    31
      38    35    33    31    27
      40    31    29    27    24
      42    27    26    24    20
      44    24    22    20    17
      46    20    18    17    13
      48    17    15    13     9
      50    13    11     9     6
      52     9     8     6     2
      54     6     4     2     0
      56     2     0     0     0

## Formal appendix   Definitions and proofs

Reading copy in ASCII. Use the accompanying Lean file for exact syntax and execution.

    P657.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S657
    theorem localFaces (d t : Nat) (a : 4 <= d)
        (b : 4*d <= 3*t) (c : t%2 = 0)
        (j : d = 4  ->  t%4 = 0) : 8 <= t := by omega
     
    theorem partnerDegree (k n : Nat) (a : n = 2)
        (h : k <= 1) (b : k > 0) (e : k%n = 0) :
        False := by subst n; omega
     
    theorem centers (m c : Nat) (x : 3*c <= m) :
        c <= m / 3 := by omega
     
    theorem available (s a c r : Nat) (v : Nat) (u : s <= a+v)
        (w : v <= c+r) : s <= a+c+r := by omega
     
    theorem robust (a c t s p : Nat) (n : 57 <= s)
        (g : s <= a+c+t)
        (v : s <= 60  ->  18*t <= 10*p)
        (y : s <= 122  ->  16*t <= 10*p)
        (z : 8*t <= 10*p) :
        10*p >= min (18*(57-(a+c))) (16*(61-(a+c))) := by omega
     
    theorem four (a c p : Nat) (a4 : a <= 4) (c1 : c <= 1)
        (h : 10*p >= min (18*(57-(a+c))) (16*(61-(a+c)))) :
        90 <= p := by omega
     
    theorem six (a c p : Nat) (a6 : a <= 6) (c2 : c <= 2)
        (h : 10*p >= min (18*(57-(a+c))) (16*(61-(a+c)))) :
        85 <= p := by omega
    theorem fluxPrice (l n m : Nat) (inc : l + 2*n <= 2*m) :
        (l = 0  ->  n <= m)  /\  (l > 0  ->  n+1 <= m) := by omega
    #print axioms fluxPrice
    #print axioms localFaces
    #print axioms partnerDegree
    #print axioms centers
    #print axioms available
    #print axioms robust
    #print axioms four
    #print axioms six
    end S657

