# A square gap forcing a cover of odd pairs

Zijia Zhang · 2026-12-29 · Working paper. Research, writing and formalization assisted by ChatGPT.

With symmetric directions and at most 1206 odd pairs, each odd edge has an end of direction degree at least twelve or odd degree more than 54 above direction degree.

## II   Covering both graphs

Let R denote the doubled odd count and W the union in the abstract. For an odd edge outside W choose the endpoint x of larger odd degree k. Denote its direction degree by d and zero-row count by z. Study 758 bounds z by k minus one.

Study 757 first forces k plus twice d below 58. Increasing z thus lowers the required R. Substitute the largest allowed value to get

    R >= 3364-59d+k^2+(2d-58)k
    R >= 2523-d-d^2+(k+d-29)^2

Both degrees are even so the square contributes at least one. At d at most ten we need R at least 2414, contradicting the cap 2412.

## A local limit

In this endpoint test alone d equal to ten and k either eighteen or twenty attain 2414. Evenness of the odd count still pushes the next candidate R to 2416.

## Scope of verification

Lean checks endpoint substitution and all low-degree square budgets.

For each direction degree enumerate positive even degrees and zero counts allowed across an edge, giving the required doubled odd count.

## Rounding the square floor

For each direction degree enumerate positive even degrees and zero counts allowed across an edge, giving the required doubled odd count.

        d    minimum R    even k    z
        0         2524        28   27
        2         2518        26   25
        4         2504        24   23
        6         2482        22   21
        8         2452        20   19
       10         2414        18   17
       12         2368        16   15
       14         2314        14   13
       16         2260        16   15

## Formal appendix   Definitions and proofs

Reading copy in ASCII. Use the accompanying Lean file for exact syntax and execution.

    P761.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S761
    def val (k d : Nat) := 3364+k*(k+2*d)
    theorem grid : forall  i : Fin 6, forall  j : Fin 33,
        2414+59*(2*i.val)+58*(2*j.val) <= val (2*j.val) (2*i.val) := by decide 
        +kernel
    theorem push (k d z R : Nat) (p : z < k) (a : k+2*d <= 58)
        (b : 3306+k+z*(k+2*d) <= R+57*d+58*z) :
        val k d <= R+59*d+58*k := by
      have e := Nat.mul_le_mul_left (k-(z+1)) a
      rw [Nat.sub_mul,Nat.sub_mul, Nat.add_mul, Nat.add_mul] at e
      have g := Nat.mul_le_mul_right (k+2*d) (show z+1 <= k by omega)
      rw [Nat.add_mul] at g
      unfold val
      omega
    #print axioms grid
    #print axioms push
    end S761

