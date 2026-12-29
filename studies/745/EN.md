# Triangle capacity and an integer envelope at a common centre

Zijia Zhang · 2026-12-29 · Working paper. Research, writing and formalization assisted by ChatGPT.

With zero directions, linking assigned odd pairs to incident copies gives a local linear majorant pinned at seven and nine active neighbours.

## V   Corrections and Petersen counts

Let U support the odd-table graph H and suppose directions vanish. Assign each H edge to its unique common neighbour v. Write q for its neighbours in U, e for assigned edges, t for incident copies and z for assigned edges with odd correction.

Assigned edges form an even-degree graph, so at even q every degree is at most q minus two. Otherwise use the complete graph. Also e is at most three times t plus z since each uncorrected-in-parity edge needs a copy giving only three pairs on its three neighbours at v.

    M(q) = q floor((q-1)/2)         M(0)=0
    e <= min(M(q),30)+3(t-10)_+ + z

## Two points of contact

Seven neighbours give 21 pairs and nine give 30 after truncation. Using q times its predecessor as abscissa, eight neighbours allow only 24 pairs, below the joining line. Beyond nine use the constant cap.

    10e + 9024[q>=56] <= 3q(q-1)+84+30(t-10)_+ + 10z

At q at least 56 the triple second moment plus 84 less 300 leaves at least 9024. Keep this surplus when two special partners occur together.

## Scope of verification

Lean checks the local bound for all 58 possible neighbour counts and the transfer of excess.

Compare the even-degree edge maximum for each neighbourhood size to thirty pairs from ten copies.

## Centre capacities and slack

Compare the even-degree edge maximum for each neighbourhood size to thirty pairs from ten copies.

       q     max even    capped     ordinary slack    bonus
       0           0         0                84         0
       1           0         0                84         0
       2           0         0                90         0
       3           3         3                72         0
       4           4         4                80         0
       5          10        10                44         0
       6          12        12                54         0
       7          21        21                 0         0
       8          24        24                12         0
       9          36        30                 0         0
      10          40        30                54         0
      11          55        30               114         0
      12          60        30               180         0
      13          78        30               252         0
      14          84        30               330         0
      15         105        30               414         0
      16         112        30               504         0
      17         136        30               600         0
      18         144        30               702         0
      19         171        30               810         0
      20         180        30               924         0
      21         210        30              1044         0
      22         220        30              1170         0
      23         253        30              1302         0
      24         264        30              1440         0
      25         300        30              1584         0
      26         312        30              1734         0
      27         351        30              1890         0
      28         364        30              2052         0
      29         406        30              2220         0
      30         420        30              2394         0
      31         465        30              2574         0
      32         480        30              2760         0
      33         528        30              2952         0
      34         544        30              3150         0
      35         595        30              3354         0
      36         612        30              3564         0
      37         666        30              3780         0
      38         684        30              4002         0
      39         741        30              4230         0
      40         760        30              4464         0
      41         820        30              4704         0
      42         840        30              4950         0
      43         903        30              5202         0
      44         924        30              5460         0
      45         990        30              5724         0
      46        1012        30              5994         0
      47        1081        30              6270         0
      48        1104        30              6552         0
      49        1176        30              6840         0
      50        1200        30              7134         0
      51        1275        30              7434         0
      52        1300        30              7740         0
      53        1378        30              8052         0
      54        1404        30              8370         0
      55        1485        30              8694         0
      56        1512        30              9024      9024
      57        1596        30              9360      9024

## Formal appendix   Definitions and proofs

Reading copy in ASCII. Use the accompanying Lean file for exact syntax and execution.

    P745.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S745
    def cap (q : Nat) := q*((q-1)/2)
    def bonus (q : Nat) := if 56 <= q then 9024 else 0
    theorem grid : forall  i : Fin 58,
        10*min (cap i.val) 30+bonus i.val <= 3*(i.val*(i.val-1))+84 := by decide 
        +kernel
    theorem envelope (q e t z : Nat) (r : q <= 57)
        (a : e <= cap q) (b : e <= 3*t+z) :
        10*e+bonus q <= 3*(q*(q-1))+84+30*(t-10)+10*z := by
      have h := grid <q,by omega>
      dsimp only at h
      omega
    #print axioms grid
    #print axioms envelope
    end S745

