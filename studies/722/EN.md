# Weighted cover thresholds and selectable subsets

Zijia Zhang · 2026-12-29 · Working paper. Research, writing and formalization assisted by ChatGPT.

For zero directions and between one and 2459 odd tables every cover has at least 58 vertices. In particular 58 vertices have odd degree plus internal host degree at least 58.

## III   Supports and weights with zero directions

Take an inclusion-minimal subcover of any smaller cover. Through size 29 Study 665 applies since empty directions require no extra vertices. Sizes 30 through 57 cost at least 2460 by Study 721. Every cover therefore contains 58 distinct vertices.

Let U be active in H, k the H degree and q the host degree into U. On each H edge xy Studies 647 and 656 give the two cross constraints

    k(x)+q(y) >= 58      k(y)+q(x) >= 58

On adding, one endpoint has its own sum at least 58. For any integer a the active points with k above a or q at least 58 minus a also cover H. The first cover suits summation, the second separates light and heavy points. They need not coincide.

## Scope of verification

Lean verifies the forbidden cover range and reversal of endpoints.

Test all integer thresholds by enumerating endpoint degrees with both partner constraints.

## Covers at a fixed degree threshold

Test all integer thresholds by enumerating endpoint degrees with both partner constraints.

     cut    min left q   min right q    pairs checked
       0            58             58              841
       2            56             56              841
       4            54             54              841
       6            52             52              841
       8            50             50              841
      10            48             48              841
      12            46             46              841
      14            44             44              841
      16            42             42              841
      18            40             40              841
      20            38             38              841
      22            36             36              841
      24            34             34              841
      26            32             32              841
      28            30             30              841
      30            28             28              841
      32            26             26              841
      34            24             24              841
      36            22             22              841
      38            20             20              841
      40            18             18              841
      42            16             16              841
      44            14             14              841
      46            12             12              841
      48            10             10              841
      50             8              8              841
      52             6              6              841
      54             4              4              841
      56             2              2              841

## Formal appendix   Definitions and proofs

Reading copy in ASCII. Use the accompanying Lean file for exact syntax and execution.

    P722.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S722
    theorem price : forall  w : Fin 58, 30 <= w.val  -> 
        2460 <= w.val*(112-w.val) := by decide +kernel
    theorem covers (k l q r a : Nat) (x : 58 <= k+r)
        (y : 58 <= l+q) :
        (58 <= k+q  \/  58 <= l+r)  /\  (a < k  \/  58-a <= r) := by omega
    #print axioms price
    #print axioms covers
    end S722

