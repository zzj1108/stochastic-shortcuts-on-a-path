import Std
namespace Study453

theorem binary (x y z : Bool) : x=y ∨ y=z ∨ z=x := by
  cases x <;> cases y <;> cases z <;> decide
theorem rows (R : Nat) (lo : 30+30≤R+20) (hi : R≤7*6)
    (a : R=40 → 5*R≤5*30+R)
    (b : R=41 → ∃ x y z : Bool, x≠y ∧ y≠z ∧ z≠x) : R=42 := by
  have h : R≠41 := by
    intro e
    obtain ⟨x,y,z,u,v,w⟩ := b e
    rcases binary x y z with q|q|q
    · exact u q
    · exact v q
    · exact w q
  omega
theorem projections (n : Nat) (a : n+30*4=6*5*4) : n=0 := by omega

-- audit
#print axioms binary
#print axioms rows
#print axioms projections
end Study453
