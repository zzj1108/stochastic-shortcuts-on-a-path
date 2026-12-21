import Std
namespace Study311
theorem unique (p q s : Nat) (a : p+s=1) (b : q+s=1) : p=q := by omega
theorem reciprocal {T : Type} (r s : T → T → Prop)
 (a : ∀ x y, r x y → s x y) (b : ∀ x y, s x y → r x y) : r=s := by
 funext x y
 exact propext ⟨a x y,b x y⟩
#print axioms unique
#print axioms reciprocal
end Study311
