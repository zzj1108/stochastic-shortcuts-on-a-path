import Std
namespace Study463

theorem unique {α : Type} {x y r s : α} (E : α → α → Prop)
    (u : ∀ a b, E x a → E y a → E x b → E y b → a=b)
    (a : E x r) (b : E y r) (c : E x s) (d : E y s) : r=s := u r s a b c d
theorem transfer (F G K T R : Int) (p : T=56*F+G-K)
    (z : R=T-55*F) : R=G+F-K := by omega
theorem count : 57*56/2 - 56 = 1540 ∧ 55*56=3080 := by decide

-- audit
#print axioms unique
#print axioms transfer
#print axioms count
end Study463
