import Std
namespace Study331
theorem scalar (c : Nat) (h : c<4) (a : c≠0) (b : c≠1) : c=2 ∨ c=3 := by omega
theorem hole {T : Type} (available chosen covers : T → Prop)
 (h : ∀ x, chosen x → available x) (miss : ∀ x, available x → ¬covers x)
 (e : ∃ x, chosen x ∧ covers x) : False := by
 obtain ⟨x,u,v⟩ := e
 exact miss x (h x u) v
#print axioms scalar
#print axioms hole
end Study331
