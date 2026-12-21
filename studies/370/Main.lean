import Std
namespace Study370

theorem regular {U V : Type} (r : U → Nat) (c : V → Nat)
    (grid : ∀ i j, r i=c j) (i k : U) (j t : V) :
    r i=r k ∧ c j=c t := by
  exact ⟨(grid i j).trans (grid k j).symm,(grid i j).symm.trans (grid i t)⟩

theorem parts (s : List Nat) (positive : ∀ x ∈ s, 0<x) :
    s.length ≤ s.sum := by
  induction s with
  | nil => simp
  | cons h t ih =>
    have a := positive h (by simp)
    have b := ih (fun x hx => positive x (by simp [hx]))
    simp only [List.length_cons,List.sum_cons]
    omega

theorem odd (s : List Nat) (e : ∀ x ∈ s, x%2=0) : s.sum%2=0 := by
  induction s with
  | nil => rfl
  | cons x t ih =>
    have a := e x (by simp)
    have b := ih (fun y hy => e y (by simp [hy]))
    rw [List.sum_cons]; omega

theorem joint (c d r : Nat) (l : c≤55) (k : d+1=c)
    (sum : r+d=2*1540) : d≤54 ∧ r=3081-c ∧ 3026≤r := by omega

-- audit
#print axioms regular
#print axioms parts
#print axioms odd
#print axioms joint
end Study370
