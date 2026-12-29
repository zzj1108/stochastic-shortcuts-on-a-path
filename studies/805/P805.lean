import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S805
def localOK (i x : Nat) := i ≤ 4 ∧ 6 ≤ x+i*(4-i)
theorem point (i x : Nat) (h : localOK i x) :
    2 ≤ x ∧ 4 ≤ i+x ∧ (i+x=4 → i=1 ∨ i=2) := by
  unfold localOK at h
  have u : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by omega
  rcases u with a|a|a|a|a <;> subst i <;> simp at h <;> omega
theorem add (L : List (Nat × Nat)) (h : ∀ p ∈ L, localOK p.1 p.2) :
    2*L.length ≤ (L.map Prod.snd).sum ∧
    4*L.length ≤ (L.map Prod.fst).sum+(L.map Prod.snd).sum := by
  induction L with
  | nil => decide
  | cons x xs ih =>
    have t := point _ _ (h x (by simp))
    have a := ih (fun p q => h p (by simp [q]))
    simp only [List.map_cons,List.sum_cons,List.length_cons]
    omega
#print axioms point
#print axioms add
end S805
