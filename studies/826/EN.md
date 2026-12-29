# Three successive bounds on the direction degree sum

Zijia Zhang · 2026-12-29 · Working paper. Research, writing and formalization assisted by ChatGPT.

For symmetric D and R at most 2588 the direction degree sum T is at most 466. Each round supplies the next local hypothesis.

## III   Symmetric directions and projections

Use the high region of Study 823 with direction degree at least six. Write w for its size and h and l for the two degree sums. Initially T is at most R since d never exceeds k. Let a, b and p denote the intercept, slope coefficient and price floor in a row of Study 825.

    p w <= R       120l+a w <= 10R+b h

The successive caps on w are 184, 92 and 80. Bound its square by the current cap times w to obtain the first inequality. The second comparison holds in all three rounds.

    65h <= 65l+(455+cap)w       (120+b)(455+cap) <= 130a

Thus Study 823 gives 120 less b times T at most twenty times R. The divisors 70, 96 and 111 yield floors of 739, 539 and 466. All caps use the same high region.

## Scope of verification

Lean derives the three caps from aggregate prices and one mixing estimate.

Check spectral slack at every high-region size and list the remainder after rounding each rational budget.

## Three linear combinations

Check spectral slack at every high-region size and list the remainder after rounding each rational budget.

      cap in    w cap    min slope gap   cap out   remainder
        2588      184              570       739          30
         739       92              532       539          16
         539       80             1185       466          34

## Formal appendix   Definitions and proofs

Reading copy in ASCII. Use the accompanying Lean file for exact syntax and execution.

    P826.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S826
    theorem reduce (R T w h l : Nat) (a : R <= 2588) (b : T=h+l)
        (u : 65*h <= 65*l+455*w+w*w) (v : T <= R)
        (p : T <= 2588  ->  14*w <= R  /\  120*l+840*w <= 10*R+50*h)
        (q : T <= 739  ->  28*w <= R  /\  120*l+610*w <= 10*R+24*h)
        (r : T <= 539  ->  32*w <= R  /\  120*l+540*w <= 10*R+9*h) :
        T <= 739  /\  T <= 539  /\  T <= 466 := by
      obtain <_,p1> := p (by omega)
      have x := Nat.mul_le_mul_right w (show w <= 184 by omega)
      have m : T <= 739 := by omega
      obtain <_,p2> := q m
      have y := Nat.mul_le_mul_right w (show w <= 92 by omega)
      have n : T <= 539 := by omega
      obtain <_,p3> := r n
      have z := Nat.mul_le_mul_right w (show w <= 80 by omega)
      omega
    #print axioms reduce
    end S826

