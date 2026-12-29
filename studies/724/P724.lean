import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S724
theorem clip (k r a : Nat) (h : k*r ≤ a+k*k) :
    k*(r-k) ≤ a := by
  rw [Nat.mul_sub]; omega
theorem monotone (xs : List Nat) (f h : Nat → Nat)
    (q : ∀ x ∈ xs, f x ≤ h x) :
    (xs.map f).sum ≤ (xs.map h).sum := by
  induction xs with
  | nil => simp
  | cons x t ih =>
    have a := q x (by simp)
    have b := ih (fun x h => q x (by simp [h]))
    simp only [List.map_cons,List.sum_cons]
    omega
#print axioms clip
#print axioms monotone
end S724
