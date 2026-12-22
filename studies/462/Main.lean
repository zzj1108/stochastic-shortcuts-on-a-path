import Std
namespace Study462

theorem same {α : Type} (R : α → α → Prop) (x y z r s : α)
    (u : ∀ p q, R x p → R z p → R x q → R z q → p=q)
    (a : R x r ∧ R y r) (b : R y r ∧ R z r) (c : R x s ∧ R z s) :
    r=s := u r s a.1 b.2 c.1 c.2
theorem edges : 57*1540=87780 ∧ 55*56=3080 ∧
    3250*87780*56=5187000*3080 := by decide
theorem allZero (L : List Nat) : L.sum=0 ↔ ∀ a ∈ L, a=0 := by
  induction L with
  | nil => simp
  | cons x xs ih => simp [ih]

-- audit
#print axioms same
#print axioms edges
#print axioms allZero
end Study462
