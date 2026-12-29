# Paying the shortfall on weight-six columns

Zijia Zhang · 2026-12-29 · Working paper. Research, writing and formalization assisted by ChatGPT.

For at least 319 active points with zero directions, P plus m reaches 142. Partner incidences cover a shortfall at three copies. Hexagon reconstruction limits one-copy exceptions.

## V   Copy bounds and zero-copy tests

Suppose N equal to P plus m is at most 141. Study 846 gives u at most 360. Call twos, fours and sixes light. Their partner set W has size at most seven. Study 696 excludes weights eight through 52. As in Study 843 some heavy vertex outside W has at least 54 heavy partners. Thus at least 48 heavies are outside W. Write l for exterior lights.

A clean light with t incidences up to three has weight at least t times the difference of eight and twice t by Study 679. Two would give eight. One and three require weight exactly six. Let r and j count these two cases outside W. Study 847 gives r at most seven.

## Payment at the partner end

Let T be actual incidences inside W. Charge nine per exterior heavy and four per light, discounting three and one respectively. Reserve nine per exterior correction endpoint. The three-copy points have six distinct partners each in W. At most twice m of these contacts are paid by odd corrections.

    4l+9h+T <= 10P+9m+3r+j         6j <= 6T+2m
    10N >= 4(l+h)+5h-3r >= 4(312)+5(48)-21 = 1467

Actual incidences have been separated by side of W. The final inequality contradicts the assumption.

## Scope of verification

Lean verifies the low-incidence classification and combination with partner costs.

Compute a floor on remote points unique to their copy. For up to three copies list admissible light weights.

## Pointwise cost at low incidence

Compute a floor on remote points unique to their copy. For up to three copies list admissible light weights.

     copies   unique floor   light possibilities
          1              6                  [6]
          2              8                   []
          3              6                  [6]
          4              0            [2, 4, 6]
          5              0            [2, 4, 6]
          6              0            [2, 4, 6]
          7              0            [2, 4, 6]
          8              0            [2, 4, 6]
          9              0            [2, 4, 6]
         10              0            [2, 4, 6]

## Formal appendix   Definitions and proofs

Reading copy in ASCII. Use the accompanying Lean file for exact syntax and execution.

    P848.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S848
    theorem low : forall  i : Fin 4, let t := i.val
        0 < t  ->  t*(8-2*t) <= 6  ->  (t=1  \/  t=3)  /\  t*(8-2*t)=6 := by decide
         +kernel
    theorem payment (u w l h T r j P m : Nat)
        (a : 319 <= u) (b : w <= 7) (c : u=w+l+h)
        (d : 48 <= h) (e : r <= 7)
        (f : 4*l+9*h+T <= 10*P+9*m+3*r+j)
        (g : 6*j <= 6*T+2*m) : 1467 <= 10*(P+m) := by omega
    #print axioms low
    #print axioms payment
    end S848

