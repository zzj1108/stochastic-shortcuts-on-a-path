# Excluding low ranks in the root-seven case

Zijia Zhang · 2026-12-29 · Working paper. Research, writing and formalization assisted by ChatGPT.

In the even branch the quartic remainder of Study 683 has rank at least 1231. Its support has vertex cover number at least 616 and matching number at least 411.

## IV   Spectral constraints on even tables

Use the signed adjacency G of Studies 681 and 683. In the symmetric case take any actual edge ratio h and in the skew case zero. Let R be the quartic Q less hG. The variables m and k below count sevens and cubic packets after normalizing the overall sign.

For rank r at most 1230 in the root-seven branch, summing the square of u plus 60 in Study 784 gives k at most 297. Studies 783 and 787 require a nonnegative gap.

    m=3250-r-3k
    gap=3353876500-1657852m-4971690k-2800r-3024(1520-2k)

Eliminating m gives coefficients 1655052 for r and 7914 for k. Even the most favorable corner gives minus 674562. This uses the square and divisibility constraints together.

## Other branches and support

Packets of four, root one and root three give 1426, 1611 and 1363 by the trace budgets of Study 683. Thus 1231 holds throughout. A vertex cover of size c gives rank at most twice c. A zero-diagonal real symmetric R has a nonsingular principal minor of order r. Every cycle of a nonzero permutation term supplies a matching of at least one third of its length, giving 411 overall.

## Scope of verification

Lean deduces the rank and both consequences from four multiplicity conditions. The text identifies the spectral, square and determinant inputs.

Recover the multiplicity of seven from dimension and intersect the translated square and determinant constraints. Only necessary conditions are tested.

## Integer feasibility for the residual spectrum

Recover the multiplicity of seven from dimension and intersect the translated square and determinant constraints. Only necessary conditions are tested.

        rank     max k by square     best det gap     survivors
        1226                 285         -7389738             0
        1227                 288         -5710944             0
        1228                 291         -4032150             0
        1229                 294         -2353356             0
        1230                 297          -674562             0
        1231                 300          1004232           127
        1232                 304          2690940           305
        1233                 307          4369734           308
        1234                 310          6048528           311
        1235                 313          7727322           314

## Formal appendix   Definitions and proofs

Reading copy in ASCII. Use the accompanying Lean file for exact syntax and execution.

    P788.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S788
    inductive Packet (r : Int) : Prop where
      | full (z : Int) (a : r+4*z=3250) (b : 31418*z <= 14355250)
      | one (m : Int) (a : m+r=3250) (b : 40043584*m <= 65646672000)
      | three (m : Int) (a : m+r=3250) (b : 30206016*m <= 57015504000)
      | seven (m k U S T : Int) (a : m+3*k+r=3250)
          (u : U= -1498250+1286*m-102*k)
          (b : S+1653796*m+4964178*k=3346622500)
          (t : T+169*m+313*k=302250)
          (p : 0 <= S+120*U+3600*r)
          (d : 2800*r+3024*(1520-2*k) <= S+24*T)
    theorem rankFloor (r : Int) (h : Packet r) : 1231 <= r := by
      cases h with
      | seven m k U S T a u b t p d =>
        by_cases l : r <= 1230
        * have c : k <= 297 := by omega
          omega
        * omega
      | _ => omega
    theorem support (r c j : Int) (h : Packet r) (a : r <= 2*c)
        (b : r <= 3*j) : 616 <= c  /\  411 <= j := by
      have l := rankFloor r h
      omega
    #print axioms rankFloor
    #print axioms support
    end S788

