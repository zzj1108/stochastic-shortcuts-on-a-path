import Std
set_option autoImplicit false
namespace Signs
theorem nonnegative (xs : List Int) (h : ∀ a ∈ xs, 0≤a) : 0≤xs.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have a := h x (by simp)
    have b := ih (fun y hy => h y (by simp [hy]))
    rw [List.sum_cons];omega

theorem noStrictRow (xs : List Int) (h : ∀ a ∈ xs, 0≤a) (z : xs.sum=0) :
    ∀ a ∈ xs, a=0 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have b : ∀ a ∈ xs, 0≤a := fun y hy => h y (by simp [hy])
    have c := nonnegative xs b
    have d := h x (by simp)
    rw [List.sum_cons] at z
    intro a ha
    rcases List.mem_cons.mp ha with rfl | hy
    · omega
    exact ih b (by omega) a hy

theorem lineGap (L d : Nat) (u : L≤225) (s : 8*30≤L+7*d) : 3≤d := by omega

theorem zeros (r L : Nat) (l : L≥219) (sum : L≤(8-r)*49) : r≤3 := by omega

theorem maxDegree (m : Nat) (pairs : 29 ≤ 8*(m-1)) : m≥5 := by omega

theorem holes (z k c : Nat) (b : z≤2) (n : c+z=7)
    (len : k+30=7*c) : k=19-7*z ∧ 5≤c := by omega

#print axioms noStrictRow
#print axioms lineGap
#print axioms zeros
#print axioms maxDegree
#print axioms holes
end Signs
