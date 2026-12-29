# A logarithmic square certificate on the full spectral interval

Zijia Zhang · 2026-12-29 · Working paper. Research, writing and formalization assisted by ChatGPT.

For real roots of absolute value at most 57 other than minus six, a polynomial square plus 24 translated squares controls log distance. Minus six is charged separately.

## IV   Spectral constraints on even tables

Let y be x plus six, v its absolute value and u equal six times y squared less 183 times y plus 79. The absolute row sum of signed adjacency bounds v by 63. Log two is at most seven tenths. In the integral of Study 785 the constant contributes two thirds and bounding the remaining geometric factor by nine eighths gives at most one thirty-sixth.

    u^2+24v^2 >= 2800+4374 log v       v>0

Study 785 handles v at most one. On one to two with positive y, minus u is at least 98. On two to 28 this concave quadratic has endpoint values 263 and 341. Negative y only increases the absolute value.

On 28 to 32 use only 24 times 28 squared and the bound for five log twos. On 32 to 63 use 32 and six log twos instead. This covers every positive distance.

At zero distance the left side is 6241, above 2800 plus 3024. It compensates for each minus-six root removed from the determinant.

## Scope of verification

Lean checks rational endpoint and zero charges. The text extends them over their intervals.

Recompute polynomial lower bounds on a rational grid, using numerical logarithms only to display slack.

## Interval audit

Recompute polynomial lower bounds on a rational grid, using numerical logarithms only to display slack.

        v left     v right     sampled min gap
             1           2            6828.000
             2          28           63433.174
            28          32            3990.264
            32          63          141305.871

## Formal appendix   Definitions and proofs

Reading copy in ASCII. Use the accompanying Lean file for exact syntax and execution.

    P786.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S786
    theorem ends :
        10*98^2 >= 28000+4374*7  /\  10*263^2 >= 28000+4374*35  /\ 
        240*28^2 >= 28000+4374*35  /\  240*32^2 >= 28000+4374*42  /\ 
        79^2 >= 2800+3024  /\  25*10 <= 36*7 := by decide
    #print axioms ends
    end S786

