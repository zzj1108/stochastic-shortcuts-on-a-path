# The tangent at eleven and a price for small covers

Zijia Zhang · 2026-12-29 · Working paper. Research, writing and formalization assisted by ChatGPT.

At doubled odd count at most 2412, odd degree sum K on the canonical common cover is bounded below by 72 times its size less a quadratic correction.

## II   Covering both graphs

Use W of Study 761, of size w. Partition into X where k exceeds d plus 54 and the rest Y. Study 757 charges each X vertex at least 72. In Y direction degree d is at least twelve and g directions remain inside. Study 764 gives

    k >= d+12(d-g) >= 132-10g

The second estimate gives up two units per exterior direction. Multiplication by eleven then matches the tangent of Study 765 at eleven.

    22g <= g(g-1)+132       11k+5g(g-1) >= 792

## Deducting only where necessary

No second moment is charged on X. Summing the factorial moments over Y costs at most w times its predecessor. Thus

    11K >= 792w-5w(w-1)

Local equality holds at d,g,k all twelve. Global equality would additionally require every distinct pair in W to have a common direction neighbour in Y.

## Scope of verification

Lean proves the pointwise combination and two-part summation.

For each direction degree scan internal degrees and compute the least slack at minimum permitted odd degree.

## Tightness of local constants

For each direction degree scan internal degrees and compute the least slack at minimum permitted odd degree.

        d    best g      minimum slack
       12        12                 0
       14        14               272
       16        14               558
       18        14               844
       20        14              1130
       22        14              1416
       24        14              1702
       26        14              1988
       28        14              2274
       30        14              2560
       32        14              2846
       34        14              3132
       36        14              3418
       38        14              3704
       40        14              3990
       42        14              4276
       44        14              4562
       46        14              4848
       48        14              5134
       50        14              5420
       52        14              5706
       54        14              5992
       56        14              6278

## Formal appendix   Definitions and proofs

Reading copy in ASCII. Use the accompanying Lean file for exact syntax and execution.

    P766.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S766
    theorem localBound (d g k Q : Nat) (a : 12 <= d) (b : g <= d)
        (c : d+12*(d-g) <= k) (t : 22*g <= Q+132) :
        792 <= 11*k+5*Q := by omega
    theorem total (x y K L Q M : Nat) (a : 72*x <= K)
        (b : 792*y <= 11*L+5*Q) (c : Q <= M) :
        792*(x+y) <= 11*(K+L)+5*M := by omega
    #print axioms localBound
    #print axioms total
    end S766

