# Two deductions for host edges and the cap of twenty-two

Zijia Zhang · 2026-12-29 · Working paper. Research, writing and formalization assisted by ChatGPT.

Keeping the directed host edge count within the cover excludes the two boundary sizes 23 and 24.

## II   Covering both graphs

Use Study 766 with p the size of Y, E the directed host edge count inside W and M the product of w and its predecessor. Odd pairs are nonedges, so at most half of M less E occur inside. The ordered pairs of Study 765 must also exclude adjacent vertices.

    2K+E <= 2412+M       792w+5E <= 11K+5M

The deductions apply to distinct necessary conditions. Since the sum of g over Y is at most E, Study 766 further gives

    72w+60p <= K+10E       72w <= K+60p

The last bound uses only degree twelve on Y. At size 23 the first pair forces E at most 34 while the last pair requires more. At size 24 only five arcs are allowed. Study 768 finishes the reduction.

## Scope of verification

Lean eliminates both boundary values from the two deductions and the direction costs.

Enumerate internal arc counts and second-class sizes and count survivors with and without deductions.

## Integer candidates at the short end

Enumerate internal arc counts and second-class sizes and count survivors with and without deductions.

       w   before    after    first feasible arcs
      14     1235     12280                  
      15     1486     14760                  
      16     1770     17580                  
      17     2090     18890                  
      18     2467     14830                  
      19     2870     10460                  
      20     3130      59012                 
      21     3430      22524                 
      22     3730       5136                 
      23     4070        0-                  
      24     4410        0-                  

## Formal appendix   Definitions and proofs

Reading copy in ASCII. Use the accompanying Lean file for exact syntax and execution.

    P769.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S769
    theorem trim (w K E p : Nat) (a : w <= 24)
        (b : 2*K+E <= 2412+w*(w-1))
        (c : 792*w+5*E <= 11*K+5*(w*(w-1)))
        (d : 72*w+60*p <= K+10*E) (h : 72*w <= K+60*p) : w <= 22 := by
      by_cases t : w <= 22
      * exact t
      rcases show w=23  \/  w=24 by omega with r|r <;> subst w <;> omega
    #print axioms trim
    end S769

