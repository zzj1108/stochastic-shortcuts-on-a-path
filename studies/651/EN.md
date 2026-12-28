# Counting odd tables by shortened codes without swap balance

Zijia Zhang · 2026-12-29 · Working paper. Research, writing and formalization assisted by ChatGPT.

In a hypothetical degree-57 Moore graph of diameter two, if the number of even permutations is odd in any separated table, this happens in at least 112 tables. No assumption on transposition totals is imposed. Below 116 odd tables only a single bipartite shape remains.

## 1   Two global cancellations

Each nonedge admits 3080 separated third points. Let e count even transports, calling the table odd if e is odd. Let H be the binary adjacency matrix of odd tables, with s active vertices and B edges. It vanishes on the diagonal and edges of the host adjacency A.

Section 1 of Study 639 gives the first identity. The same decomposition gives the second. The concurrent term has zero row sums and the switched edge matrix has row sums Ad with d of total zero. The other terms sum by rows to A squared times d plus Ad, which vanishes.

    A H A = 0        H 1 = 0

Also B is even. Modulo two each table may count odd transports instead. Fix neighborhood orders. Each triple sign bit is the sum of its three matching bits, invariant under rotation and reversal. The triple occurs in three tables. Summing instead over nonedges gives 3080 occurrences of each bit.

## 2   From two-sided cancellation to rank

Keep the active coordinates and let F be the corresponding columns of A. Its kernel K of dimension d is the shortened adjacency code obtained by restricting support and removing the remaining coordinates. Write H also for its active principal block.

    F H F^t = 0       H(image F^t) within K

The image of the transpose has codimension d, so H has rank at most 2d. A nonzero H requires nonzero K. The kernel distance argument of Study 647 gives minimum weight 58. Two independent words and their sum have total weight at most twice s, forcing s at least 87.

## 3   Basis rows at intermediate lengths

Since active rows have positive even weights, B is at least s. It suffices to treat s through 115. Across all words in K each coordinate is nonzero at most half the time. Hence

    58(2^d-1) <= s 2^(d-1)       d <= 6

Choose r independent rows as a basis. Every active coordinate occurs in some basis row or its entire column vanishes. The remaining rows weigh at least two. Thus for s at least 87

    2B >= s + 2(s-r) >= 3(87)-24 = 237

This already exceeds the target of 116 edges after division by two. No separate cap on heavy rows is needed.

## 4   Explicit rank-two structure

Below 87 we have d equal to one. The nonzero alternating matrix H has rank exactly two. Take a generator w of K. Since H cannot kill a codimension-one subspace, Section 2 places w in its image. Extend by a second basis vector y. Then

    H = w y^t + y w^t

Indeed compress H with a left inverse of the two basis columns and its transpose. The result is an invertible alternating matrix of order two, necessarily the exchange matrix. Both vectors have even weight by the row sums.

Group coordinates by values (1,0), (1,1), (0,1) with sizes a,b,c. Different groups are completely joined and each group is independent. Replacing y by y plus w permits positive a. The sizes have the same parity, a plus b is at least 58 and b plus c is positive.

## 5   Edge count and the only low value

    B = ab + c(a+b)

If c is at least two the count reaches 116. If c is one then a,b are odd and B would be odd. When c vanishes both parts are even and at least two, giving product at least twice the length minus four. Below 116 the length must be 58 and the smaller side two. The only low value is 112, from the complete bipartite graph with parts two and 56.

## 6   Reproducible scope

Lean checks code averaging, basis-row charging and the rank-two floor. The program enumerates class sizes by support length. Matrix identities, the image argument and total transport parity are proved in the text.

## Shortened code dimensions

Caps from length and distance alone. The last column uses basis-row coverage.

       s     d   rank    edge>=
      58     1      2        85
      59     1      2        87
      60     1      2        88
      61     1      2        90
      62     1      2        91
      63     1      2        93
      64     1      2        94
      65     1      2        96
      66     1      2        97
      67     1      2        99
      68     1      2       100
      69     1      2       102
      70     1      2       103
      71     1      2       105
      72     1      2       106
      73     1      2       108
      74     1      2       109
      75     1      2       111
      76     1      2       112
      77     1      2       114
      78     1      2       115
      79     1      2       117
      80     1      2       118
      81     1      2       120
      82     1      2       121
      83     1      2       123
      84     1      2       124
      85     1      2       126
      86     1      2       127
      87     2      4       127
      88     2      4       128
      89     2      4       130
      90     2      4       131
      91     2      4       133
      92     2      4       134
      93     2      4       136
      94     2      4       137
      95     2      4       139
      96     2      4       140
      97     2      4       142
      98     2      4       143
      99     2      4       145
     100     2      4       146
     101     2      4       148
     102     3      6       147
     103     3      6       149
     104     3      6       150
     105     3      6       152
     106     3      6       153
     107     3      6       155
     108     3      6       156
     109     4      8       156
     110     4      8       157
     111     4      8       159
     112     4      8       160
     113     5     10       160
     114     5     10       161
     115     6     12       161

## Rank-two enumeration

Only row parity and length of a selected codeword are imposed.

      s    min    a     b     c
     58    112     2    56     0
     59    115     1    57     1
     60    116     2    58     0
     61    119     1    59     1
     62    120     2    60     0
     63    123     1    61     1
     64    124     2    62     0
     65    127     1    63     1
     66    128     2    64     0
     67    131     1    65     1
     68    132     2    66     0
     69    135     1    67     1
     70    136     2    68     0
     71    139     1    69     1
     72    140     2    70     0
     73    143     1    71     1
     74    144     2    72     0
     75    147     1    73     1
     76    148     2    74     0
     77    151     1    75     1
     78    152     2    76     0
     79    155     1    77     1
     80    156     2    78     0
     81    159     1    79     1
     82    160     2    80     0
     83    163     1    81     1
     84    164     2    82     0
     85    167     1    83     1
     86    168     2    84     0

## Formal appendix   Definitions and proofs

Reading copy in ASCII. Use the accompanying Lean file for exact syntax and execution.

    P651.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S651
    theorem binaryCancel (a b : Bool) :
        (a ^^ b ^^ b) = a := by cases a <;> cases b <;> decide
     
    theorem codeCount (s n : Nat) (h : (2*n-1)*58 <= s*n)
        (lim : s <= 115) : n <= 58 := by
      have p := Nat.mul_le_mul_right n lim
      omega
     
    theorem twoWords (a b c s : Nat)
        (x : a+b >= 58) (y : b+c >= 58) (z : a+c >= 58)
        (h : a+b+c <= s) : s >= 87 := by omega
     
    theorem rankCost (s r b l : Nat) (x : s <= l)
        (y : l + 2*(s-r) <= 2*b) (h : s >= 87)
        (j : r <= 12) : b >= 119 := by omega
     
    theorem rankTwo (a b c : Nat) (ac : 0 < a)
        (h : a+b >= 58) (nontriv : b+c > 0)
        (p : (a+b)%2=0) (q : (a+c)%2=0) :
        112 <= a*b+c*(a+b) := by
      by_cases t : 2 <= c
      * have g := Nat.mul_le_mul_right (a+b) t
        omega
      by_cases v : c = 1
      * have bb : 1 <= b := by omega
        have g := Nat.mul_le_mul_left (a-1) (show 1 <= b by omega)
        rw [Nat.sub_mul a 1 b,Nat.one_mul,Nat.mul_one] at g
        have r := Nat.mul_le_mul_right b (show 1 <= a by omega)
        rw [Nat.one_mul] at r
        rw [v,Nat.one_mul]
        omega
      * have aa : 2 <= a := by omega
        have bb : 2 <= b := by omega
        have g := Nat.mul_le_mul_left (a-2) bb
        rw [Nat.sub_mul a 2 b,Nat.sub_mul a 2 2] at g
        have r := Nat.mul_le_mul_right b aa
        omega
     
    theorem evenWeight (b : Nat) (h : 115 <= b) (e : b%2=0) :
        116 <= b := by omega
    #print axioms binaryCancel
    #print axioms codeCount
    #print axioms twoWords
    #print axioms rankCost
    #print axioms rankTwo
    #print axioms evenWeight
    end S651

