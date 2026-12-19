import Std
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace Exterior193
def energy : List Int → Int
  | [] => 0
  | x::xs => x*x + energy xs
theorem sq (x : Int) : 0 ≤ x*x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have t := Int.mul_nonneg (show 0 ≤ -x by omega) (show 0 ≤ -x by omega)
    simpa only [Int.neg_mul, Int.mul_neg, Int.neg_neg] using t
theorem positive (xs : List Int) : 0 ≤ energy xs := by
  induction xs with
  | nil => exact Int.le_refl _
  | cons x xs ih => exact Int.add_nonneg (sq x) ih
theorem zeroEnergy (xs : List Int) (h : energy xs = 0) :
    ∀ x ∈ xs, x = 0 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [energy] at h
    have := positive xs
    have := sq x
    have hx : x*x = 0 := by omega
    have e := Int.mul_eq_zero.mp hx
    simp only [List.mem_cons]
    rintro y (rfl|hy)
    · omega
    · exact ih (by omega) y hy
theorem endpoint (a b : List Int) (m : Int)
    (h : 56*m-7*m-49*m=energy a+energy b) :
    (∀ x ∈ a, x=0) ∧ (∀ y ∈ b, y=0) := by
  have := positive a
  have := positive b
  exact ⟨zeroEnergy a (by omega), zeroEnergy b (by omega)⟩
#print axioms sq
#print axioms positive
#print axioms zeroEnergy
#print axioms endpoint
end Exterior193
