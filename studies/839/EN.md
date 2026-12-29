# A 1712-table bound on shortest cuts

Zijia Zhang · 2026-12-29 · Working paper. Research, writing and formalization assisted by ChatGPT.

If the smaller side of an asymmetric cut has just 58 points, at least 1712 tables are odd. The accounting combines heavy partners, unmarked points and crossing edges.

## IV   Common covers and directed cuts

Use Studies 837 and 838 and assume s at most 87. The outward count t is at most the sum of H degrees on Y. Count two per marked point and at most twice s in excess, since Y has only two cut contacts per point.

Cross-layer H edges at unmarked points use at least one off-cut incidence, at most twice s in total. Same-layer partners have H degree k at least ten, so four times k is at most five times the difference of k and two. Their degrees sum to at most five halves of s. Each unmarked same-layer incidence is paid once at its other end.

    t <= 2a+2s+2s+5s/2          3248 <= 8a+36s

Using fourteen and 87 from Study 838 gives only 3244, a contradiction. Thus B reaches 1624 plus 88. Each cost can be relaxed separately to the same upper budget since all appear positively on the upper side.

## Scope of verification

Lean excludes excess below 88 using the class budgets and the preceding two bounds.

At each partner cutoff, find the first excess surviving the relaxed moment and heavy-degree inequalities.

## Choice of partner cutoff

At each partner cutoff, find the first excess surviving the relaxed moment and heavy-degree inequalities.

     cutoff   witnesses    excess    marks cap
          2          27        76            7
          4          25        84            9
          6          23        87           11
          8          21        88           14
         10          19        88           18
         12          17        87           26
         14          15        83           44
         16          13        73          100
         18          11        56          232
         20           9        39          640

## Formal appendix   Definitions and proofs

Reading copy in ASCII. Use the accompanying Lean file for exact syntax and execution.

    P839.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S839
    theorem shortCut (B s t a x y z : Nat) (p : B=1624+s)
        (q : 3248 <= 4*t+10*s) (r : s <= 87  ->  a <= 14)
        (u : t <= 2*a+x+y+z) (v : x <= 2*s) (w : y <= 2*s)
        (h : 2*z <= 5*s) : 1712 <= B := by omega
    #print axioms shortCut
    end S839

