# Recentering the residual square to limit cubic multiplicity

Zijia Zhang · 2026-12-29 · Working paper. Research, writing and formalization assisted by ChatGPT.

At residual dimension at most 1230 the cubic multiplicity is at most 297. The restriction uses a translation by 60 applied only on the remaining eigenvalues.

## IV   Spectral constraints on even tables

Use U and S of Study 783. Translate u by a constant a before summing squares over the r residual roots. This retains the sign of the first moment.

    0 <= S+2aU+a^2 r

At excessive k the identity m equal to 3250 less r and three times k makes U negative. With a equal to 60 the test is already negative at r equal to 1230 and k equal to 298.

After eliminating m a unit increase in r raises the right side by 1503076 while a unit increase in k lowers it by 477990. This excludes the whole region with r at most 1230 and k at least 298.

No simultaneous translation of removed eigenvalues is needed. They enter only through subtraction in the original residual moments.

## Scope of verification

Lean deduces the multiplicity cap from the moment conditions and the dimension relation.

At rank 1230 enumerate integer packet counts for various translations, retaining the largest multiplicity consistent with nonnegative squares.

## Choosing the translation

At rank 1230 enumerate integer packet counts for various translations, retaining the largest multiplicity consistent with nonnegative squares.

        shift    max k     first negative sum
           20      312                -27090
           25      307               -146490
           30      303                -48780
           35      301               -132750
           40      300               -316410
           45      298                  -180
           50      298               -261630
           55      297                -23190
           60      297               -122040
           65      297               -159390
           70      297               -135240
           75      297                -49590
           80      298               -538830
           85      298               -369780
           90      298               -139230
           95      299               -602370
          100      299               -288420

## Formal appendix   Definitions and proofs

Reading copy in ASCII. Use the accompanying Lean file for exact syntax and execution.

    P784.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S784
    theorem cap (m k r U S : Int)
        (a : r+m+3*k=3250) (h : r <= 1230)
        (b : U= -1498250+1286*m-102*k)
        (c : S+1653796*m+4964178*k=3346622500)
        (p : 0 <= S+120*U+3600*r) : k <= 297 := by omega
    #print axioms cap
    end S784

