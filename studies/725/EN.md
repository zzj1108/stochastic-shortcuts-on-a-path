# Two local prices and a minimal common slope

Zijia Zhang · 2026-12-29 · Working paper. Research, writing and formalization assisted by ChatGPT.

Combining projection demand with the high-sum cover gives two linear prices of slope 59. For the prescribed intercept outside the selection, integer slope 58 fails.

## III   Supports and weights with zero directions

With zero directions take the 58 points S of Study 722 with k plus q at least 58. Define local net supply as supply less demand in Study 724. Its sum is nonnegative.

    f = kq-k(58-k)_+
    f <= 59(k+q-58)               on S
    f <= 59(k-2)+2q-112           outside S in U

Through k equal to 58 the first estimate enlarges a nonnegative multiplier. Above 58 split off 58q and bound q by 57 in the remainder. For the second inequality from two to 56 demand is at least 112 while every extra degree supplies at most 57.

From k at least 58 the second estimate follows because twice the difference of k and two reaches 112. At k equal to 58 and q equal to 57, slope 58 falls short by 56. This tests the local relaxation only.

## Scope of verification

Lean proves both inequalities without an upper bound on even degree, separating the tail above 58.

At each even degree scan internal degrees zero to 57. The last column tries slope 58 outside the selection.

## Minimum slack in the slope certificate

At each even degree scan internal degrees zero to 57. The last column tries slope 58 outside the selection.

      k    selected    other   other at 58
      2           0        0             0
      4           0      108           106
      6           0      208           204
      8           0      300           294
     10           0      384           376
     12           0      460           450
     14           0      528           516
     16           0      588           574
     18           0      640           624
     20           0      684           666
     22           0      720           700
     24           0      748           726
     26           0      768           744
     28           0      780           754
     30           0      784           756
     32           0      780           750
     34           0      768           736
     36           0      748           714
     38           0      720           684
     40           0      684           646
     42           0      640           600
     44           0      588           546
     46           0      528           484
     48           0      460           414
     50           0      384           336
     52           0      300           250
     54           0      208           156
     56           0      108            54
     58           0        0           -56
     60          61        4           -54
     62          65        8           -52
     64          69       12           -50
     66          73       16           -48

## Formal appendix   Definitions and proofs

Reading copy in ASCII. Use the accompanying Lean file for exact syntax and execution.

    P725.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S725
    theorem selected (k q : Nat) (b : q <= 57) (s : 58 <= k+q) :
        k*q+59*58 <= k*(58-k)+59*(k+q) := by
      by_cases h : k <= 58
      * have a := Nat.mul_le_mul_right (k+q-58) (show k <= 59 by omega)
        have z := Nat.mul_le_mul_left k s
        rw [Nat.mul_sub,Nat.mul_add] at a
        rw [Nat.mul_add] at z
        rw [Nat.mul_sub]; omega
      * have a := Nat.mul_le_mul_right (k-58) b
        have e := Nat.mul_le_mul_right q (show 58 <= k by omega)
        rw [Nat.mul_sub,Nat.mul_comm q] at a
        omega
    theorem other (k q : Nat) (l : 2 <= k) (p : k%2=0) (b : q <= 57) :
        k*q+112 <= k*(58-k)+59*(k-2)+2*q := by
      have a := Nat.mul_le_mul_right (k-2) b
      have e := Nat.mul_le_mul_right q l
      rw [Nat.mul_sub, Nat.mul_comm q k] at a
      by_cases h : 58 <= k
      * omega
      have c : forall  i : Fin 57, 2 <= i.val  -> 
          112 <= i.val*(58-i.val) := by decide +kernel
      have w : 112 <= k*(58-k) := c <k,by omega> l
      omega
    #print axioms selected
    #print axioms other
    end S725

