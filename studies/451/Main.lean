import Std
namespace Study451

theorem overlap (k u : Nat) (a : 20+20=u+k) (b : u≤30) : 10≤k := by omega
theorem equality (one two : Nat) (a : one+two=30) (b : one+2*two=60) :
    one=0 ∧ two=30 := by omega
theorem size (q : Nat) (a : 20*q=30*2) : q+1=4 := by omega
theorem partition (s : List Nat) (a : ∀ x ∈ s, x=4) : s.sum≠6 := by
  suffices s.sum=4*s.length by omega
  induction s with
  | nil => simp
  | cons x xs ih =>
    have p := ih (fun y h => a y (by simp [h]))
    have q := a x (by simp)
    simp only [List.sum_cons,List.length_cons]
    omega

-- audit
#print axioms overlap
#print axioms equality
#print axioms size
#print axioms partition
end Study451
