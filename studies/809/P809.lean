import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S809
theorem lengths (L : List Nat) (p : ∀ i ∈ L, 3 ≤ i) :
    3*L.length ≤ L.sum := by
  induction L with
  | nil => decide
  | cons a l ih =>
    have x := p a (by simp)
    have y := ih (fun i h => p i (by simp [h]))
    simp only [List.length_cons,List.sum_cons]
    omega
theorem equal (n e : Nat) (h : 3*n ≤ e) (p : 4 ≤ n) (q : e ≤ 12) :
    n=4 ∧ e=12 := by omega
#print axioms lengths
#print axioms equal
end S809
