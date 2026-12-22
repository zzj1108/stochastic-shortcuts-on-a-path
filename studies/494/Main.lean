import Std
namespace Study494

theorem sizeCases : ∀ n : Fin 57, 0<n.val → 56%n.val=0 →
    n.val=1 ∨ n.val=2 ∨ n.val=4 ∨ n.val=7 ∨ n.val=8 ∨ n.val=14 ∨ n.val=28 ∨ n.val=56 := by decide
theorem sylow (n k : Nat) (p : n=7*k+1) (h : n≤8) :
    n=1 ∨ n=8 := by omega
theorem exhaust (a b : Nat) (x : a=8*6) (y : a+b=56) : b=8 := by omega

-- audit
#print axioms sizeCases
#print axioms sylow
#print axioms exhaust
end Study494
