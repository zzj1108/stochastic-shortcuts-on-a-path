import ParityMain

set_option autoImplicit false
set_option maxHeartbeats 3000000

namespace Shortcuts.Horizon
open Finset

/-- Sum of the mismatch degrees on the active set. Only the three
upper bounds 28, 14 and 8 on block size are required. -/
theorem mismatch_bound {V : Type} {b d : ℕ} {S : Finset V} {g : V → ℕ}
    (size : b*d = 56) (lo : 2 ≤ b) (hi : b < 56)
    (low : 9 ≤ S.card) (high : S.card ≤ 57)
    (deg : ∀ x ∈ S, 1 ≤ g x ∧ g x < S.card ∧ 57-S.card ≤ (g x-1)*(d-1)) :
    b+2 ≤ S.card ∧ 27 ≤ ∑ x ∈ S, g x ∧
    (4 ≤ b → 45 ≤ ∑ x ∈ S, g x) ∧ (7 ≤ b → 57 ≤ ∑ x ∈ S, g x) := by
  obtain ⟨x,hx,mn⟩ := exists_min_image S g (card_pos.mp (by omega))
  obtain ⟨pos,lt,bound⟩ := deg x hx
  have db : 2 ≤ d := by
    by_contra! z
    have w := Nat.mul_le_mul_left b (show d ≤ 1 by omega)
    omega
  have ca : b+2 ≤ S.card := by
    by_contra! z
    have a := Nat.mul_le_mul_right (d-1) (show g x-1 ≤ S.card-2 by omega)
    have t := Nat.mul_le_mul_right d (show S.card-2 ≤ b-1 by omega)
    rw [Nat.sub_mul b 1 d,one_mul,size] at t
    rw [Nat.mul_sub (S.card-2) d 1,mul_one] at a
    omega
  have total : S.card * g x ≤ ∑ y ∈ S, g y := by
    simpa using (sum_le_sum (s := S) (f := fun _ => g x) (g := g) mn)
  have small : d ≤ 28 := by
    have := Nat.mul_le_mul_right d lo
    omega
  have medium : 4 ≤ b → d ≤ 14 := by
    intro p
    have := Nat.mul_le_mul_right d p
    omega
  have large : 7 ≤ b → d ≤ 8 := by
    intro p
    have := Nat.mul_le_mul_right d p
    omega
  refine ⟨ca,?_⟩
  by_cases many : 7 ≤ g x
  · have := Nat.mul_le_mul_left S.card many
    omega
  have six : g x ≤ 6 := by omega
  interval_cases g x <;> norm_num at bound total <;> omega

#print axioms mismatch_bound
end Shortcuts.Horizon
