import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S748
def Cases (u P m : Nat) : Prop :=
  (165 ≤ u ∧ 4*u+6*105 ≤ 10*(P+m)) ∨
  (221 ≤ u ∧ 4*u+5*95 ≤ 10*(P+m)) ∨
  (265 ≤ u ∧ 4*u+5*45 ≤ 10*(P+m)) ∨
  (288 ≤ u ∧ 4*u+5*24 ≤ 10*(P+m)) ∨
  (∃ l h T : Nat, 275 ≤ u ∧ u=l+h+5 ∧ 25 ≤ h ∧
    4*l+9*h+T ≤ 10*P+9*m ∧ 2*l ≤ 6*T+2*m)
theorem endgame (u P m : Nat) (c : Cases u P m) : 126 ≤ P+m := by
  rcases c with a|a|a|a|⟨l,h,T,a,b,c,d,e⟩ <;> omega
#print axioms endgame
end S748
