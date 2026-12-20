import Std
set_option autoImplicit false
namespace Extension

theorem cover (a b m : Nat) (n : a+b=8)
    (g : m≤41) (c : 36+(a-1)*(a-2)/2+(b-1)*(b-2)/2≤m) : False := by
  have t : ∀ u v : Fin 9, u.val+v.val=8 →
      42≤36+(u.val-1)*(u.val-2)/2+(v.val-1)*(v.val-2)/2 := by decide +kernel
  have := t ⟨a,by omega⟩ ⟨b,by omega⟩ n
  simp only at this
  omega

theorem rare (M p : Nat) (h : M≥4) (c : 42≤57-p ∨ p≤5*(7-M)) :
    p≤15 := by omega
theorem local31 (L d : Nat) (h : L≤233) (b : 248≤L+7*d) : 3≤d := by omega
theorem local32 (L d : Nat) (h : L≤234) (b : 256≤L+7*d) : 4≤d := by omega
theorem offPair (L cost : Nat) (h : L≤233) (s : 31+cost≤L+49)
    (noPure : 38*7≤cost) : False := by omega
theorem impossible25 (n : Nat) (cnt : 4*n=25) : False := by omega
theorem holes (r n k : Nat) (hr : 1≤r) (up : r≤3)
    (eq : n+7*r=24) (cols : n=3*k) : r=3 ∧ n=3 ∧ k=1 := by omega
theorem rest (r a b : Nat) (hr : 1≤r) (up : r≤3) (col : a≤2)
    (bound : b≤7*(3-r)) (sum : 1+a+b+7*r=24) : a=2 := by omega
theorem massBound (L : Nat) (small : L≤233) (mass : 57*33≤8*L) : False := by omega
theorem global (P L : Nat) (n : P+L=400) (old : P=400 ∨ P≤173)
    (step : 227≤L → L≤230 → 57*33≤8*L) : P=400 ∨ P≤169 := by
  by_cases h : 227≤L ∧ L≤230
  · have := step h.1 h.2;omega
  omega
#print axioms cover
#print axioms rare
#print axioms local31
#print axioms local32
#print axioms impossible25
#print axioms holes
#print axioms rest
#print axioms global
end Extension
