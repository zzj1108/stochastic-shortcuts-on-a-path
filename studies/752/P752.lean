import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S752
theorem collision {α : Type} (N : α → α → Prop) (z y u v : α)
    (one : ∀ a b, N z a → N a y → N z b → N b y → a=b)
    (a : N z u) (b : N u y) (c : N z v) (e : N v y) : u=v :=
  one u v a b c e
theorem weight (k d t a v : Nat) (h : v+2*a=k+t)
    (i : a ≤ k) (j : a+d ≤ t) :
    d ≤ v ∧ k ≤ v+t ∧ t ≤ v+k ∧ (v=0 → d=0 ∧ k=t) := by omega
#print axioms collision
#print axioms weight
end S752
