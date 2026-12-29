# A threshold of 1660 for asymmetric directions

Zijia Zhang · 2026-12-29 · Working paper. Research, writing and formalization assisted by ChatGPT.

Asymmetric directions require at least 1660 odd tables and 1624 odd corrections. These floors use different matrix properties.

## III   Global bounds and odd corrections

By Study 772 a nontrivial cut has smaller side u at least 58. Its label g is A applied to an even vector. Host degree is odd and order even so complementation preserves evenness. Nonminimum cases start at 60.

    3 cut >= 168u-u(u-58)       3250 cut >= 50u(3250-u)

From 60 to 1625 at least one estimate gives cut at least 3320. Each odd pair and each odd correction can pay at most two directions, giving at least 1660 of each. At 58 Study 778 gives 1666 odd pairs while the correction floor remains 1624 by Study 772.

## Why the estimates differ

Study 775 used vanishing AHA. The odd correction graph adds copy parities to H and need not inherit that cancellation. Without copies the graphs coincide, so both counts reach 1660.

## Scope of verification

Lean excludes every smaller cost at nonminimum cuts and joins the minimum-cut case.

Compare both cut bounds and aggregate minima over intervals.

## Minimum costs by side interval

Compare both cut bounds and aggregate minima over intervals.

      from    to     argmin    cut     half
        60    61         60     3320     1660
        62    63         62     3390     1695
        64    65         64     3456     1728
        66    67         66     3520     1760
        68    69         68     3582     1791
        70    79         70     3640     1820
        80    99         80     3902     1951
       100   199        100     4847     2424
       200   399        200     9385     4693
       400   799        400    17539     8770
       800  1625        800    30154    15077

## Formal appendix   Definitions and proofs

Reading copy in ASCII. Use the accompanying Lean file for exact syntax and execution.

    P779.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S779
    theorem grid : forall  i : Fin 1566, let s := i.val+60
        3*3320+s*(s-58) <= 168*s  \/  3250*3320 <= 50*s*(3250-s) := by decide 
        +kernel
    theorem large (s cut : Nat) (a : 60 <= s) (b : s <= 1625)
        (p : 168*s <= 3*cut+s*(s-58)) (q : 50*s*(3250-s) <= 3250*cut) :
        3320 <= cut := by
      have h := grid <s-60,by omega>
      dsimp only at h
      rw [show s-60+60=s by omega] at h
      omega
    theorem join (s B m c : Nat) (lo : 58 <= s) (p : s%2=0)
        (u : 3248 <= c) (a : c <= 2*B) (b : c <= 2*m)
        (x : s=58  ->  1666 <= B) (y : 60 <= s  ->  3320 <= c) :
        1660 <= B  /\  1624 <= m := by omega
    #print axioms grid
    #print axioms large
    #print axioms join
    end S779

