import Std
namespace Study548

theorem impossible (m p : Nat) (h : p=5 ∨ p=11) (t : p*p*m=55) : False := by
  rcases h with h|h <;> subst p <;> omega
theorem normalize (a b : Int) (u : a=0) (v : a+b=1) : a=0 ∧ b=1 := by omega
theorem restore (c d : Nat) (x : c+1=d+1) : c=d := by omega

-- audit
#print axioms impossible
#print axioms normalize
#print axioms restore
end Study548
