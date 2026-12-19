import Std
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace Exterior197
theorem routes {V : Type} (E : V → V → Prop)
    (g : ∀ x y p q, x ≠ y → E x p → E p y → E x q → E q y → p=q)
    (x : V) (f : V → V) (s : V → Prop)
    (walk : ∀ p, s p → E x p ∧ E p (f p) ∧ x ≠ f p)
    (p q : V) (hp : s p) (hq : s q) (h : f p = f q) : p=q := by
  obtain ⟨a,b,c⟩ := walk p hp
  obtain ⟨d,e,_⟩ := walk q hq
  rw [← h] at e
  exact g x (f p) p q c a b d e
theorem capacity (a b s : Int) (u : s=0 ∨ (a≤s ∧ b≤s))
    (v : s=7 ∨ (a≤7-s ∧ b≤7-s)) :
    s=0 ∨ s=7 ∨ (a≤3 ∧ b≤3) := by omega
#print axioms routes
#print axioms capacity
end Exterior197
