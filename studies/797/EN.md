# A floor of 454 copies for uncorrected even tables

Zijia Zhang · 2026-12-29 · Working paper. Research, writing and formalization assisted by ChatGPT.

For even tables five times the copy count plus twice the correction count reaches 2266. With no corrections this gives at least 454 Petersen copies.

## V   Copy incidences and obstructions

Let d count nonzero corrections, a their distinct endpoints and z the corrected vertices of departure degree at least 13. Let U sum the excesses of correction degrees over four. By the bilateral conservation of Study 689 and Study 732,

    a <= d         U <= 4(d-a)

Write F for four times the endpoint count plus the four tails of Study 795. Each induced Petersen copy appears at ten vertices. Summing Study 796 gives

    3*4532+6z <= 3F+6z <= 30P+12a+U <= 30P+12d-8(d-a)
    3*2266+3z+4(d-a) <= 3(5P+2d)

When d vanishes, five times P reaches 2266, hence P reaches 454. The previous 431 came from one tail. Here the four peelings share s and are charged according to thresholds crossed.

## Where the bounds cross

Studies 791 and 740 also give thirty times P plus twice d at least 4458 plus m, the odd correction count. The incidence bound dominates for small d. The table bound can dominate for large d. Equality at 2266 forces zero z and a equal to d, without proving attainment.

## Scope of verification

Lean verifies aggregation, rounding and the concentration constraint near equality.

Compare the table and four-level incidence bounds. The concentration column assumes at least four missing endpoints and two corrected high vertices as an arithmetic test only.

## Sensitivity to a small correction budget

Compare the table and four-level incidence bounds. The concentration column assumes at least four missing endpoints and two corrected high vertices as an arithmetic test only.

         d      table      paired    concentrated
         0        149         454               -
         1        149         453               -
         2        149         453               -
         3        149         452               -
         4        149         452               -
         8        149         450             452
        12        148         449             450
        20        148         446             447
        40        146         438             439
        80        144         422             423
       160        138         390             391
       320        128         326             327
       640        106         198             199
       800         96         134             135
       900         89          94              95
       920         88          86              87
      1000         82          54              55
      1100         76          14              15

## Formal appendix   Definitions and proofs

Reading copy in ASCII. Use the accompanying Lean file for exact syntax and execution.

    P797.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S797
    theorem total (P d a z U F : Nat) (f : 4532 <= F) (h : a <= d)
        (u : U <= 4*(d-a)) (p : 3*F+6*z <= 30*P+12*a+U) :
        3*2266+3*z+4*(d-a) <= 3*(5*P+2*d)  /\  2266 <= 5*P+2*d  /\ 
        (d=0  ->  454 <= P)  /\  (5*P+2*d=2266  ->  z=0  /\  a=d) := by omega
    theorem tables (P d m b : Nat) (l : 2229 <= b)
        (h : 2*b+m <= 30*P+2*d) : 4458+m <= 30*P+2*d := by omega
    #print axioms total
    #print axioms tables
    end S797

