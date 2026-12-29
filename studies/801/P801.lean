import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S801
def pairs (L : List Nat) := (L.map (fun n => n/2)).sum
def bits (L : List Nat) := (L.map (fun n => n%2)).sum
theorem splitCounts (L : List Nat) : L.sum=bits L+2*pairs L := by
  induction L with
  | nil => decide
  | cons n l ih =>
    simp only [bits,pairs,List.map_cons,List.sum_cons] at ih ⊢
    omega
theorem cut (L : List Nat) (f F b z : Nat) (a : L.sum=2*f)
    (h : f ≤ F) (t : b ≤ bits L+z) :
    bits L%2=0 ∧ b+2*pairs L ≤ 2*F+z := by
  have q := splitCounts L
  omega
#print axioms splitCounts
#print axioms cut
end S801
