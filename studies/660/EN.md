# From direction covers to a global table of bounds for swap corrections

Zijia Zhang · 2026-12-29 · Working paper. Research, writing and formalization assisted by ChatGPT.

In a hypothetical degree-57 Moore graph of diameter two, let P count Petersen copies and d count nonedges where the separated transposition total differs from the even permutation count. We prove that 30P plus d is at least 128. Furthermore d at most seven implies P at least 76, and d at most 36 implies P at least 17. The proof includes a vertex-cover estimate on general direction graphs and a threshold of 1425 odd corrections for a nonzero cut.

## 1   The objective and an inequality without balance

Let X be a simple graph of parameters (3250,57,0,1). Each Petersen copy is counted once by its induced vertex set. Write p for the number of copies on a nonedge xy. Across 3080 separated triples use the remaining transport permutations on 54 letters. Let T count all transpositions and e count even permutations. A permutation may contribute several transpositions.

Study 443 with the revision in Study 621 counts unique centers of opposite cells to give p plus T equal to 1540. Define the correction as T minus e. Let d count nonzero corrections and m count odd corrections.

    1540-e = p+delta       m <= d

Each Petersen copy contains thirty nonedges, so at most 30P tables have nonzero p. Study 653 forces at least 128 deviations from 1540. A union bound gives

    30P + d >= 128

No positivity or absence of cancellation has been assumed. Without copies at least 128 tables must be imbalanced. Excluding zero still requires an independent upper bound or another incompatibility.

## 2   Cost of asymmetric directions

Write A for adjacency and H,Z,R for the parity matrices of e,p and the correction. Then R is H plus Z, has even degrees and has even edge count m. Study 655 places each R edge at its unique center and records the angle degrees modulo two in D. The sum of D and its transpose is a host cut of size at most 2m.

This cut is constrained more strongly than an arbitrary host cut. By Study 639 its vertex label g is Ad0, where d0 is the row-sum vector of the unswitched matrix and has total zero. Since A squared equals A plus J, we obtain Ag equal to g. The constant one vector is also fixed because the degree is odd.

For a nontrivial cut both side indicators are nonzero fixed vectors. The distance argument of Study 647 gives smaller size s at least 58. Combining with the real spectral estimate of Study 652 yields

    2m >= 50s(3250-s)/3250 >= 50(58)(3192)/3250 > 2848

Thus m is at least 1425 and in fact at least 1426 by parity. We apply this for m at most 56, so D is symmetric with even degrees.

## 3   A common cover for multiple direction cycles

First suppose D is nonempty with n nonisolated vertices C and h edges. Then n is at least five and at most h, which is at most m. Let U be the active set of H. At each i in C collect the neighbors outside C touching only i among members of C.

Each other member of C adjacent to i uses only its own position and has no common neighbor with i. A nonadjacent member can use just one common neighbor. Hence each group has at least 58 minus n members. By Study 655

    H + AH + HA = (I+A) D (I+A)

Every D edge gives an all-ones rectangle between its two groups. The two sides cannot both contain points outside U. Hence directions whose entire groups lie inside U form a vertex cover of D, of size r. Each uncovered vertex has two or more neighbors in the cover. Choose one pair. Two different vertices cannot choose the same pair. Thus

    n-r <= r(r-1)/2       2n <= r(r+1)

## 4   Correction endpoints and per-copy capacity

R has 2m endpoint incidences. Each nonzero directed position of D requires one incidence in an angle graph, with endpoint in C. The positions differ by center and label, costing at least 2h incidences. Each active vertex of R has degree at least two, so at most m minus h distinct R endpoints lie outside C.

Delete these endpoints from the covered groups. Each remaining point belongs to U with equal H and Z columns and therefore lies in a copy. For a copy Q let x count its vertices in C. A vertex of C in Q has three Q neighbors and one outside has at most one, since two would force their center into Q.

Total incidences from C to Q are at most n plus twice x, of which at least twice x are already used by direction edges inside C. Each covered exterior point consumes at least one remaining incidence. A copy covers at most n and of course at most ten. Consequently

    min(n,10) P >= r(58-n) - m + n

Take the smallest r satisfying the quadratic condition. Testing n from five to m gives 25, 18 and 17 at caps 8, 28 and 36 respectively. For m equal to six Study 659 uses finer remote overlaps to give 76.

## 5   When the direction graph is empty

If H is nonzero and D vanishes, Study 656 gives at least 102 for P plus the odd endpoint count, hence P at least 102 minus m. If H vanishes, Study 657 gives the following with positive parts truncated at zero.

    b = d+floor(m/3)      10P >= min {18(57-b)_+, 16(61-b)_+}

For d at most three every correction can even be eliminated in this H-zero case. Real conservation limits the endpoint count to three. At a degree-one endpoint take its sole correction partner. Their center must itself be a correction endpoint since the corresponding edge sum is nonzero. Being adjacent to both, it cannot have a nonedge partner among the three.

The only remaining nonempty shape is a triangle. Its centers lie outside the three vertices, forcing zero weighted degrees in every angle graph. One or two edges cannot achieve this, and three triangle weights with all pairwise sums zero also vanish. This restores the bound of 98 from Study 650.

## 6   Combined values and scope

Columns correspond by position. The first line caps the number of nonzero corrections and the second gives guaranteed copy counts. Neither magnitudes nor signs are restricted.

    d at most       3     4     5     7     9    29    36
    P at least     98    90    88    76    25    18    17

Lean checks the numerical cut threshold, endpoint and capacity inequalities, three ranges of direction orders and the combined cases. The program independently computes the table through 56. The translation to matrices, spectral argument, cover construction and geometric inputs from earlier studies remain written proofs.

These are quantitative necessary conditions. We have neither derived d below 128 from the Moore axioms nor settled existence of the graph.

## Envelope by nonzero table count

Column two caps the even odd-correction count. The last column minimizes over admissible counts.

      d    m    H=0    H!=0    final
      0    0     98     102      98
      1    0     98     102      98
      2    0     98     102      98
      3    0     98     102      98
      4    4     90      98      90
      5    4     88      98      88
      6    6     85      76      76
      7    6     84      76      76
      8    8     82      25      25
      9    8     80      25      25
     10   10     77      20      20
     11   10     76      20      20
     12   12     72      19      19
     13   12     71      19      19
     14   14     69      19      19
     15   14     68      19      19
     16   16     64      19      19
     17   16     63      19      19
     18   18     60      19      19
     19   18     58      19      19
     20   20     56      19      19
     21   20     54      19      19
     22   22     51      18      18
     23   22     49      18      18
     24   24     45      18      18
     25   24     44      18      18
     26   26     42      18      18
     27   26     40      18      18
     28   28     36      18      18
     29   28     35      18      18
     30   30     31      18      18
     31   30     29      18      18
     32   32     27      17      17
     33   32     26      17      17
     34   34     22      17      17
     35   34     20      17      17
     36   36     17      17      17
     37   36     15      17      15
     38   38     13      17      13
     39   38     11      17      11
     40   40      8      17       8
     41   40      6      17       6
     42   42      2      15       3
     43   42      0      15       3
     44   44      0      13       3
     45   44      0      13       3
     46   46      0      12       3
     47   46      0      12       3
     48   48      0      10       3
     49   48      0      10       3
     50   50      0       8       3
     51   50      0       8       3
     52   52      0       6       3
     53   52      0       6       3
     54   54      0       4       3
     55   54      0       4       3
     56   56      0       3       3

## Inputs for direction covers

A dash means more active direction vertices than allowed odd corrections.

      n    r   base   cap    8   28   36   56
      5    3    159     5    32   28   26   22
      6    3    156     6    26   23   21   18
      7    4    204     7    29   27   25   23
      8    4    200     8    25   23   22   19
      9    4    196     9     -   20   19   17
     10    4    192    10     -   18   17   15
     11    5    235    10     -   22   21   19
     12    5    230    10     -   22   21   19
     13    5    225    10     -   21   21   19
     14    5    220    10     -   21   20   18
     15    5    215    10     -   21   20   18
     16    6    252    10     -   24   24   22
     17    6    246    10     -   24   23   21
     18    6    240    10     -   23   23   21
     19    6    234    10     -   23   22   20
     20    6    228    10     -   22   22   20
     21    6    222    10     -   22   21   19
     22    7    252    10     -   25   24   22
     23    7    245    10     -   24   24   22
     24    7    238    10     -   24   23   21
     25    7    231    10     -   23   22   20
     26    7    224    10     -   23   22   20
     27    7    217    10     -   22   21   19
     28    7    210    10     -   21   21   19
     29    8    232    10     -    -   23   21
     30    8    224    10     -    -   22   20
     31    8    216    10     -    -   22   20
     32    8    208    10     -    -   21   19
     33    8    200    10     -    -   20   18
     34    8    192    10     -    -   19   17
     35    8    184    10     -    -   19   17
     36    8    176    10     -    -   18   16
     37    9    189    10     -    -    -   17
     38    9    180    10     -    -    -   17
     39    9    171    10     -    -    -   16
     40    9    162    10     -    -    -   15
     41    9    153    10     -    -    -   14
     42    9    144    10     -    -    -   13
     43    9    135    10     -    -    -   13
     44    9    126    10     -    -    -   12
     45    9    117    10     -    -    -   11
     46   10    120    10     -    -    -   11
     47   10    110    10     -    -    -   11
     48   10    100    10     -    -    -   10
     49   10     90    10     -    -    -    9
     50   10     80    10     -    -    -    8
     51   10     70    10     -    -    -    7
     52   10     60    10     -    -    -    6
     53   10     50    10     -    -    -    5
     54   10     40    10     -    -    -    4
     55   10     30    10     -    -    -    3
     56   11     22    10     -    -    -    3

## Formal appendix   Definitions and proofs

Reading copy in ASCII. Use the accompanying Lean file for exact syntax and execution.

    P660.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S660
    theorem cut (a b c : Nat) (x : 58 <= a) (y : a <= 1625)
        (e : 50*a*(3250-a) <= 3250*b) (cost : b <= 2*c) :
        1425 <= c := by
      have l := Nat.mul_le_mul_left (50*a) (show 1625 <= 3250-a by omega)
      by_cases t : 114 <= a
      * omega
      have v := Nat.mul_le_mul_left (50*a) (show 3137 <= 3250-a by omega)
      by_cases z : 60 <= a
      * omega
      have r := Nat.mul_le_mul_left (50*a) (show 3191 <= 3250-a by omega)
      by_cases w : 59 <= a
      * omega
      have f : a = 58 := by omega
      rw [f] at e
      omega
     
    theorem outside (h m n z : Nat)
        (inc : 2*h+2*z <= 2*m) (deg : n <= h) :
        n+z <= m := by omega
     
    theorem cover (n r : Nat) (a : n-r <= r*(r-1)/2) :
        2*n <= 2*r+r*(r-1) := by omega
     
    theorem copies (n q t x : Nat) (a : t+2*x <= q)
        (b : q <= n+2*x) : t <= n := by omega
     
    def lowerCover (n : Nat) :=
      if n <= 6 then 3 else if n <= 10 then 4 else if n <= 15 then 5
      else if n <= 21 then 6 else if n <= 28 then 7 else if n <= 36 then 8
      else if n <= 45 then 9 else 10
    def price (n m : Nat) := lowerCover n * (58-n)+n-m
     
    theorem certified28 : forall  i : Fin 24,
        17 * min 10 (i.val+5) < price (i.val+5) 28 := by decide +kernel
    theorem certified36 : forall  i : Fin 32,
        16 * min 10 (i.val+5) < price (i.val+5) 36 := by decide +kernel
    theorem certified8 : forall  i : Fin 4,
        24 * min 10 (i.val+5) < price (i.val+5) 8 := by decide +kernel
     
    def envelope (p d : Nat) :=
      (d <= 3  ->  98 <= p)  /\  (d <= 4  ->  90 <= p)  /\ 
      (d <= 5  ->  88 <= p)  /\  (d <= 7  ->  76 <= p)  /\ 
      (d <= 9  ->  25 <= p)  /\  (d <= 29  ->  18 <= p)  /\ 
      (d <= 36  ->  17 <= p)
     
    theorem combine (p d m : Nat) (a : m <= d) (b : m%2=0)
        (casesH : ( (d <= 3  ->  98 <= p)  /\ 
          min (18*(57-(d+m/3))) (16*(61-(d+m/3))) <= 10*p )
           \/  102 <= p+m  \/  (6 <= m  /\  (m = 6  ->  76 <= p)  /\ 
          (m <= 8  ->  25 <= p)  /\  (m <= 28  ->  18 <= p)  /\  (m <= 36  ->  17 
        <= p))) :
        envelope p d := by unfold envelope; omega
     
    theorem unconditional (p d a : Nat) (h : 128 <= a)
        (upper : a <= 30*p+d) : 128 <= 30*p+d := by omega
    #print axioms cut
    #print axioms outside
    #print axioms cover
    #print axioms copies
    #print axioms certified28
    #print axioms certified36
    #print axioms certified8
    #print axioms combine
    #print axioms unconditional
    end S660

