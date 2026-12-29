# The 142 bound at zero directions and small corrections

Zijia Zhang · 2026-12-29 · Working paper. Research, writing and formalization assisted by ChatGPT.

If H is nonempty and D vanishes, P plus m reaches 142. With at most five nonzero corrections at least 138 copies are necessary regardless of the direction and odd support cases.

## V   Copy bounds and zero-copy tests

Assume positive B and zero D. Write N for P plus m and u for the number of active H vertices. Studies 820 and 842 settle sizes through 259. In the range 260 to 318 Study 843 forces at least 55 heavies, sufficient from 287 onward.

From 260 to 286 charge nine everywhere if lights are absent. Otherwise there are at most five partners. For a forest use two low-degree partners from Study 699. Each sees at least 54 active and at most six light neighbors, giving at least 95 heavies. Thus

    10N >= 4(260)+5(95) = 1515

Studies 844 and 845 give 143 for a pentagon. Studies 846 through 848 treat at least 319 points. This proves 142 for all nonempty supports with zero directions.

## Removing the direction assumption

Study 660 gives even m and vanishing D for m at most four. With d at most five this applies. Use the result above for positive B. For B zero Study 800 gives five times P plus twice d at least 2266, forcing at least 452 copies in this branch.

## Scope of verification

Lean joins five support intervals and rounds separately for at most four odd corrections and for even tables.

Separate positive odd support from even tables. The former uses even m.

## Copy counts under small corrections

Separate positive odd support from even tables. The former uses even m.

      d cap    max m    positive B     zero B
          0        0           142        454
          1        0           142        453
          2        2           140        453
          3        2           140        452
          4        4           138        452
          5        4           138        452

## Formal appendix   Definitions and proofs

Reading copy in ASCII. Use the accompanying Lean file for exact syntax and execution.

    P849.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S849
    theorem combine (u N : Nat) (a : u < 165  ->  142 <= N)
        (b : 165 <= u  ->  u <= 259  ->  142 <= N)
        (c : 260 <= u  ->  u <= 286  ->  1515 <= 10*N  \/  143 <= N)
        (d : 287 <= u  ->  u <= 318  ->  4*u+275 <= 10*N)
        (e : 319 <= u  ->  142 <= N) : 142 <= N := by omega
    theorem few (P d m B : Nat) (x : m%2=0) (y : m <= d) (z : d <= 5)
        (a : B=0  ->  2266 <= 5*P+2*d)
        (b : 0 < B  ->  m <= 4  ->  142 <= P+m) :
        138 <= P  /\  (d=0  ->  142 <= P)  /\  (B=0  ->  452 <= P) := by omega
    #print axioms combine
    #print axioms few
    end S849

