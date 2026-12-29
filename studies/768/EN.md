# Three cover intervals and a complete integer certificate

Zijia Zhang · 2026-12-29 · Working paper. Research, writing and formalization assisted by ChatGPT.

With at most 1206 positive odd pairs the constructed common cover has at most 24 vertices. The short interval uses internal pair capacity and the long interval uses replication.

## II   Covering both graphs

Take the common cover W of Studies 761 and 762 of size w. Each degree reaches twelve so the cap 2412 first gives w at most 201. Write K for the sum of odd degrees on W. Each odd pair contributes at most one base unit and internal pairs another.

    M=w(w-1)        K<=2412        2K<=2412+M

Combining Studies 766 and 767, a feasible w must satisfy all three inequalities.

    1584w <= 26532+21M
    792w <= 26532+5M
    432w <= 28944+M

The first fails from 25 to 49, the second from 50 to 89 and the third from 90 to 201. Each left side less the right is concave, so endpoints suffice as well.

At 24 the first test has slack. The next study retains unused host edges to test this boundary.

## Scope of verification

Lean checks all 202 sizes and deduces the cap from aggregate inputs.

Evaluate the designated certificate throughout each interval and report minimum margin and location.

## Minimum exclusion margin by interval

Evaluate the designated certificate throughout each interval and report minimum margin and location.

       first   last     worst    minimum gap
          25     49        25            468
          50     89        50            818
          90    201        90           1926

## Formal appendix   Definitions and proofs

Reading copy in ASCII. Use the accompanying Lean file for exact syntax and execution.

    P768.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S768
    def allowed (w : Nat) : Bool :=
      let M := w*(w-1)
      decide (1584*w <= 26532+21*M  /\  792*w <= 26532+5*M  /\  432*w <= 28944+M)
    theorem scan : forall  i : Fin 202, allowed i.val=true  ->  i.val <= 24 := by 
        decide +kernel
    theorem bound (w K R : Nat) (r : R <= 2412) (a : 12*w <= K)
        (b : K <= R) (c : 2*K <= R+w*(w-1))
        (e : 792*w <= 11*K+5*(w*(w-1))) (f : 432*w <= 12*R+w*(w-1)) : w <= 24 := by
      apply scan <w,by omega>
      unfold allowed
      exact decide_eq_true (by dsimp; omega)
    #print axioms scan
    #print axioms bound
    end S768

