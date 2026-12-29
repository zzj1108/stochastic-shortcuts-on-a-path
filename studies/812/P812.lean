import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S812
theorem star (i x r n : Nat) (a : 2 ≤ n) (b : 4 ≤ i+n)
    (c : n ≤ x+r) : 4 ≤ i+x+r ∧ 2 ≤ x+r := by omega
theorem sumFive (L : List Nat) (c : Nat) (p : ∀ a ∈ L, c ≤ a) :
    c*L.length ≤ L.sum := by
  induction L with
  | nil => simp
  | cons i t ih =>
    have a := p i (by simp)
    have b := ih (fun j m => p j (by simp [m]))
    simp only [List.length_cons,List.sum_cons,Nat.mul_add,Nat.mul_one]
    omega
#print axioms star
#print axioms sumFive
end S812
