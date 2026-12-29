# An angular obstruction to equality for a light edge

Zijia Zhang · 2026-12-29 · Working paper. Research, writing and formalization assisted by ChatGPT.

With at most 870 odd tables no odd edge has both degrees at most 28. More generally a root with positive direction degree cannot attain the two-per-neighbour price.

## II   Adaptive covers of odd tables

Positive direction degree at x implies an H edge ij inside its neighbourhood, since some direction records an odd number of partners. Let q count active neighbours and K sum their H degrees. Charge two units to each remaining active point.

    K >= 2q + k(i)+k(j)-4

For B at most 870 a degree sum below 30 implies each degree is at most 26. Under the even sum restriction the smallest deficit product occurs at two and 26. Study 701 would give four times B at least 3364 plus 324, impossible.

Thus every root with directions pays at least 26 extra. Equality in Study 715 would require positive direction degree with no extra cost. Every odd edge consequently meets a vertex of degree at least 30.

## Scope of verification

Lean checks the surplus from a centred pair and light-edge exclusion.

Test degree pairs by Study 701, imposing only parity if a heavy endpoint occurs.

## Possible minimum degree sum in a neighbourhood

Test degree pairs by Study 701, imposing only parity if a heavy endpoint occurs.

      B     minimum sum   extra   witness
    840              32      28    2+30
    844              32      28    2+30
    848              32      28    2+30
    852              32      28    2+30
    856              32      28    2+30
    860              32      28    2+30
    864              32      28    2+30
    868              30      26    2+28
    872              30      26    2+28
    876              30      26    2+28
    880              30      26    2+28
    884              30      26    2+28
    888              30      26    2+28
    892              30      26    2+28
    896              30      26    2+28
    900              30      26    2+28
    904              30      26    2+28
    908              30      26    2+28
    912              30      26    2+28

## Formal appendix   Definitions and proofs

Reading copy in ASCII. Use the accompanying Lean file for exact syntax and execution.

    P716.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S716
    theorem pairs : forall  i j : Fin 14,
        let k := 2*(i.val+1)
        let l := 2*(j.val+1)
        k+l < 30  ->  3480 < 3364+(58-2*k)*(58-2*l) := by decide +kernel
    theorem contradiction (B q d K : Nat) (small : B <= 870)
        (a : 870 <= B) (b : B=870  ->  0 < d  /\  K=2*q)
        (c : 0 < d  ->  2*q+26 <= K) : False := by omega
    #print axioms pairs
    #print axioms contradiction
    end S716

