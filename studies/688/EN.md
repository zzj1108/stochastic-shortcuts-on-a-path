# At least 2058 deviating tables in the even branch

Zijia Zhang · 2026-12-29 · Working paper. Research, writing and formalization assisted by ChatGPT.

If every even-transport count is even in a hypothetical degree 57 Moore graph, at least 2058 counts differ from 1540. We combine reference paths, cover rank, conservation slack and two spectral tails. Study 674 gave 1066 in this branch.

## 1   Reducing the estimates to three integers

Suppose the deviation count b is at most 2057 with s active endpoints. Study 666 gives s at most b. For threshold k let j count vertices with exceptional degree above k. Reserve one degree unit per endpoint and use Study 686 to control excess above four.

    j <= s       s+kj <= 4114       (k-3)j <= 6(2057-s)

Take the minimum of the three integer ceilings. At small s the first is useful. Near 2057 the last decreases rapidly and permits smaller thresholds while still controlling concentration.

## 2   Adding neighborhood costs

Use U(s,c,k) of Study 687. The first tail D controls centers with at most k good neighbors. The second bounds vertices whose degrees into the endpoints and those centers sum to at least 57 minus k. By Study 685 the union with the exceptional high-degree vertices has at least 600 members, requiring

    D=U(s,0,k)        600 <= j+U(s,D,k)

Adding the sizes can only overestimate the union. No independence or disjointness is assumed.

## 3   Selecting a threshold by endpoint count

Use the following thresholds for each s with both endpoints included. The choice depends on s alone and does not adapt to individual unknown vertices.

    s     0..1833     1834..1876     1877..2049     2050..2057
    k           7              8              7              6

For each input we check positivity of the second gap, twice s plus twice D at most 9750 and the smaller ceiling of Section 1 plus the second tail at most 599. The second check licenses relaxation in Study 687. The required 600 contradicts the available 599, giving b at least 2058.

## 4   Translation to copies and limitations

By the entrywise accounting of Study 680 let P count induced Petersen copies and d and m count nonzero and odd corrections respectively. In this branch

    30P+2d >= 4116+m

Zero copies in this branch force all corrections even and at least 2058 nonzero. The conclusion addresses the even branch only. Lean checks all 2058 values of s and final elimination under explicit cover and tail hypotheses. The program scans independently and displays switch margins.

## Tight points of the piecewise certificate

One maximizer per interval. C and W give the two spectral tails.

     from    to    k      s     C     W     j   sum
        0  1833    7   1832   152   273   326   599
     1834  1876    8   1876   184   382   217   599
     1877  2049    7   2049   227   586    12   598
     2050  2057    6   2051   201   454    12   466

## Near the first switch

All columns have the same edge budget. A single column below 600 suffices.

        s       6       7       8       9
     1830     609     598     599     632
     1831     609     598     600     632
     1832     610     599     600     633
     1833     610     598     599     633
     1834     611     600     598     633
     1835     611     600     599     635
     1836     611     601     599     635
     1837     612     601     599     636
     1838     612     603     599     636
     1839     613     603     598     636
     1840     614     603     598     638
     1841     613     604     599     638
     1842     614     603     599     638
     1843     615     603     597     639
     1844     615     601     598     639
     1845     616     602     598     641
     1846     616     600     598     641
     1847     617     600     599     641
     1848     617     598     598     642

## Formal appendix   Definitions and proofs

Reading copy in ASCII. Use the accompanying Lean file for exact syntax and execution.

    P688.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S688
    def energy (s c : Nat) := 64*(3250*(s+3*c)-(s+c)^2)
    def gap (s c k : Nat) := 3250*(57-k)-57*(s+c)
    def upper (s c k : Nat) :=
      3250*energy s c/(energy s c+(gap s c k)^2)
    def choose (s : Nat) := if s <= 1833 then 7 else if s <= 1876 then 8
      else if s <= 2049 then 7 else 6
    def budget (s k : Nat) :=
      min s (min ((4114-s)/k) (6*(2057-s)/(k-3)))
    def valid (s : Nat) : Bool :=
      let k := choose s
      let c := upper s 0 k
      decide (6 <= k  /\  k <= 8  /\  0 < gap s c k  /\  2*s+2*c <= 9750  /\ 
        budget s k + upper s c k < 600)
    theorem scan : forall  i : Fin 2058, valid i.val = true := by decide +kernel
    theorem tail (s b k j : Nat) (bnd : b <= 2057) (lo : 6 <= k)
        (support : j <= s) (degree : s+k*j <= 2*b)
        (surplus : j*(k-3) <= 6*(b-s)) : j <= budget s k := by
      unfold budget
      have a : j <= (4114-s)/k := by
        apply (Nat.le_div_iff_mul_le (show 0 < k by omega)).mpr
        rw [Nat.mul_comm]
        omega
      have c : j <= 6*(2057-s)/(k-3) := by
        apply (Nat.le_div_iff_mul_le (show 0 < k-3 by omega)).mpr
        omega
      omega
    theorem conclusion (s b : Nat) (inc : s <= b)
        (inputs : forall  k : Nat, 6 <= k  ->  k <= 8  -> 
          let c := upper s 0 k
          0 < gap s c k  ->  2*s+2*c <= 9750  -> 
          exists  j, j <= s  /\  s+k*j <= 2*b  /\  j*(k-3) <= 6*(b-s)  /\ 
            600 <= j + upper s c k) : 2058 <= b := by
      apply Nat.le_of_not_gt
      intro bad
      have v : valid s = true := scan <s,by omega>
      unfold valid at v
      obtain <p,q,r,t,h> := of_decide_eq_true v
      obtain <j,x,y,z,m> := inputs _ p q r t
      have e := tail s b _ j (by omega) p x y z
      exact (Nat.not_lt_of_le (Nat.le_trans m (Nat.add_le_add_right e _))) h
    #print axioms scan
    #print axioms tail
    #print axioms conclusion
    end S688

