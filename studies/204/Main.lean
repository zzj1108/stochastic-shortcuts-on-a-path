import Std
set_option maxHeartbeats 5000000
namespace P204
theorem reconstruction {Z E : Type} (f : Z → E) (g : E → Z)
    (P : Z → E → Prop) (left : ∀ z, P z (f z)) (right : ∀ e, P (g e) e)
    (one : ∀ z e e', P z e → P z e' → e=e')
    (two : ∀ e z z', P z e → P z' e → z=z') :
    (∀ z, g (f z)=z) ∧ (∀ e, f (g e)=e) := by
  exact ⟨fun z => two _ _ _ (right _) (left _), fun e => one _ _ _ (left _) (right _)⟩
theorem matching {V : Type} (b p m : V → Nat) :
    (∀ x, b x + p x + m x = 1) ↔
    (∀ x, b x + p x ≤ 1) ∧ (∀ x, m x = 1 - (b x+p x)) := by
  constructor
  · intro h
    constructor <;> intro x <;> have := h x <;> omega
  · rintro ⟨h,k⟩ x
    have := h x
    have := k x
    omega
theorem size (d k : Nat) (u : d+21+7+42=112) (v : 2*k+16+16=112) :
    d=42 ∧ 112*d=2*2352 ∧ k=40 := by omega
#print axioms reconstruction
#print axioms matching
#print axioms size
end P204
