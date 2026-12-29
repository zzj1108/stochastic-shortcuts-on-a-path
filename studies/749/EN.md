# Partners of low-incidence vertices on large supports

Zijia Zhang · 2026-12-29 · Working paper. Research, writing and formalization assisted by ChatGPT.

With zero directions and support at least 319, copies plus odd corrections total at least 126. Using the contact second moment twice avoids a single worst-case bound on the partner count.

## V   Corrections and Petersen counts

Suppose P plus m is at most 125. Each active vertex touches an odd correction or belongs to a copy, hence support size u is at most 1250. Use W of Study 698, the union of H neighbours of clean active vertices with at most three incidences. Write w for its size. Generators weigh between six and eighteen.

By that allocation, clean active vertices outside W distribute their costs equally over copies, with load at most 30 per copy. Hence

    12(u-w) <= 30P+12m <= 3750        u <= 312+w

Through 408 only weight six can generate W by Study 696. Every partner sees at least 52 active neighbours. Seven partners cover at least 343 and nine at least 432, giving w at most six for 319 to 320 and eight for 321 to 408. Both contradict the inequality.

## Substituting the cost back

From 409 each partner has at least 40 active neighbours. Use uniqueness of common neighbours and Cauchy on degrees j into W over U. Cancel one w when positive.

    (40w)^2 <= u sum j^2 <= u(w^2+56w)
    (1600-u)w <= 56u

At u at most 1250 first obtain w at most 200. Then u is at most 512, so w is at most 26 and u at most 338, impossible. Zero w contradicts the allocation immediately.

## Scope of verification

Lean checks the two shorter intervals and the two successive integer bounds on the longer one.

Compute partner caps and residual costs at 932 support sizes allowed by the contrary assumption.

## Charges after successive relaxations

Compute partner caps and residual costs at 932 support sizes allowed by the contrary assumption.

        u    cap W     surviving     required copies plus m
      319        6           313                 126
      320        6           314                 126
      321        8           313                 126
      342        8           334                 134
      343        8           335                 134
      400        8           392                 157
      408        8           400                 160
      409       19           390                 156
      480       24           456                 183
      512       26           486                 195
      560       30           530                 212
      640       37           603                 242
      720       45           675                 270
      800       56           744                 298
      880       68           812                 325
      960       84           876                 351
     1040      104           936                 375
     1120      130           990                 396
     1200      168          1032                 413
     1250      200          1050                 420

## Formal appendix   Definitions and proofs

Reading copy in ASCII. Use the accompanying Lean file for exact syntax and execution.

    P749.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S749
    theorem endgame (u w P m : Nat) (lo : 319 <= u)
        (a : u <= 10*P+m) (b : 12*u <= 30*P+12*m+12*w)
        (c : u <= 320  ->  w <= 6) (d : u <= 408  ->  w <= 8)
        (e : 409 <= u  ->  (1600-u)*w <= 56*u) :
        126 <= P+m := by
      by_cases h : u <= 408
      * omega
      by_cases f : P+m <= 125
      * have t := e (by omega)
        have r := Nat.mul_le_mul_right w (show 350 <= 1600-u by omega)
        have v := Nat.mul_le_mul_right w (show 1088 <= 1600-u by omega)
        omega
      * omega
    #print axioms endgame
    end S749

