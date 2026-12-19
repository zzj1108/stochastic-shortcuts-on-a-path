import Std
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace Exterior198
def total : List Nat → Nat
  | [] => 0
  | a::xs => a + total xs
theorem atMost (l : List Nat) (h : ∀ x ∈ l, x ≤ 1) :
    total l ≤ l.length := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons a l ih =>
    have u := h a (by simp)
    have v := ih (fun x hx => h x (by simp [hx]))
    rw [total,List.length_cons]
    omega
theorem aligned (s : Nat) (a : s=0 ∨ s=7 ∨ s=3 ∨ s=4)
    (l : List Nat) (n : l.length=7)
    (sat : s=3 ∨ s=4 → total l=9 ∧ ∀ x ∈ l, x≤1) : s=0 ∨ s=7 := by
  apply Classical.byContradiction
  intro h
  obtain ⟨u,v⟩ := sat (by omega)
  have := atMost l v
  omega
#print axioms atMost
#print axioms aligned
end Exterior198
