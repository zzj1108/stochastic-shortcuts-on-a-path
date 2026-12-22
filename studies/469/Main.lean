import Std
namespace Study469

theorem pairUnique {α : Type} (P Q : α → Prop)
    (u : ∀ x y, P x → P y → x=y) (v : ∀ x y, Q x → Q y → x=y)
    (x y z : α) (a : P x ∨ Q x) (b : P y ∨ Q y) (c : P z ∨ Q z) :
    x=y ∨ y=z ∨ x=z := by
  rcases a with a|a <;> rcases b with b|b <;> rcases c with c|c <;> first
    | exact .inl (u _ _ a b)
    | exact .inl (v _ _ a b)
    | exact .inr (.inl (u _ _ b c))
    | exact .inr (.inl (v _ _ b c))
    | exact .inr (.inr (u _ _ a c))
    | exact .inr (.inr (v _ _ a c))
theorem detect (n : Nat) (a : n≤2 ∨ n+3=57) : 3≤n ↔ n=54 := by omega
theorem degree : 2*(3192-56-56)=6160 := by decide

-- audit
#print axioms pairUnique
#print axioms detect
#print axioms degree
end Study469
