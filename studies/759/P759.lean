import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S759
def fee (z : Nat) := z+1-z%2
theorem rounded (z n : Nat) (h : z ≤ n) (p : n%2=1) :
    fee z ≤ n ∧ 1 ≤ fee z ∧ z ≤ fee z := by unfold fee; omega
theorem add (L : List (Nat × Nat))
    (h : ∀ p ∈ L, p.1 ≤ p.2 ∧ p.2%2=1) :
    (L.map (fun p => fee p.1)).sum ≤ (L.map Prod.snd).sum := by
  induction L with
  | nil => simp
  | cons p L ih =>
    have x := h p (by simp)
    exact Nat.add_le_add (rounded _ _ x.1 x.2).1
      (ih (fun q r => h q (by simp [r])))
#print axioms rounded
#print axioms add
end S759
