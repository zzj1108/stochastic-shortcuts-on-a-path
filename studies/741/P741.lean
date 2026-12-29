import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S741
def admissible (r : Nat) (L : List (Nat × Nat)) :=
  ∀ t ∈ L, r ≤ t.1+t.2
theorem price (r : Nat) (L : List (Nat × Nat)) (h : admissible r L) :
    r*L.length ≤ (L.map Prod.fst).sum+(L.map Prod.snd).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    have b := h a (by simp)
    have c := ih (fun t ht => h t (by simp [ht]))
    simp only [List.length_cons,List.map_cons,List.sum_cons,Nat.mul_add,Nat.mul_one]
    omega
theorem weight (a b : Nat) (h : 2*a=4*b) : a=2*b := by omega
#print axioms price
#print axioms weight
end S741
