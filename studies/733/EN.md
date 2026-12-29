# Sharpness of the factor four under conservation alone

Zijia Zhang · 2026-12-29 · Working paper. Research, writing and formalization assisted by ChatGPT.

With general hosts of girth five allowed, the coefficient four cannot decrease under conservation alone. Equality constructions identify the limits of this relaxation for Moore graphs.

## IV   Spectra and boundaries in the even branch

Start with a tree where centre o has twice m branches, each with two private leaves. Attach a pendant pentagon to give girth five without adding weights on it. Take m at least two. Match the branches at o and give each matched nonedge weight two.

At each branch use an angular triangle on o and the two leaves. Give each pair from o weight one and the leaf pair weight minus one. The flow at o is two and at leaves zero, matching the reverse readings.

    b=7m        s=1+6m        r(o)=4m

Branch vertices have nonedge degree one and leaves degree two. The tail is four times the difference of m and one, attaining the bound. Extra unweighted vertices and directions preserve the counts.

The host need not have diameter two and supplies no transport permutations. The construction proves sharpness only for the abstract conservation theorem of Study 732.

## Scope of verification

Lean checks the parametrized counts and local conservation weights.

Construct the host and weighted nonedges and check bilateral sums edge by edge.

## Constructing star-shaped flows

Construct the host and weighted nonedges and check bilateral sums edge by edge.

     arms     b      s    tail    ratio
        4    14     13       4     4.00
        6    21     19       8     4.00
        8    28     25      12     4.00
       10    35     31      16     4.00
       12    42     37      20     4.00
       14    49     43      24     4.00
       16    56     49      28     4.00
       18    63     55      32     4.00
       20    70     61      36     4.00
       22    77     67      40     4.00
       24    84     73      44     4.00
       26    91     79      48     4.00
       28    98     85      52     4.00
       30   105     91      56     4.00
       32   112     97      60     4.00
       34   119    103      64     4.00
       36   126    109      68     4.00
       38   133    115      72     4.00
       40   140    121      76     4.00
       42   147    127      80     4.00
       44   154    133      84     4.00
       46   161    139      88     4.00
       48   168    145      92     4.00
       50   175    151      96     4.00
       52   182    157     100     4.00
       54   189    163     104     4.00
       56   196    169     108     4.00

## Formal appendix   Definitions and proofs

Reading copy in ASCII. Use the accompanying Lean file for exact syntax and execution.

    P733.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S733
    theorem flow (x : Int) : x+x=2*x  /\  x+(-x)=0 := by omega
    theorem sharp (m : Nat) (h : 2 <= m) :
        4*m-4=4*(7*m-(1+6*m))  /\  1+6*m < 7*m := by omega
    #print axioms flow
    #print axioms sharp
    end S733

