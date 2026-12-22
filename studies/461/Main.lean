import Std
namespace Study461

theorem forced {α : Type} (R : α → α → Prop) (a x y z : α)
    (e : R a z) (f : R x z ∨ R y z) (tri : R a z → R x z → False) :
    R y z := f.resolve_left (tri e)
theorem counts (n d e t : Nat) (a : 2*n=3250*3192)
    (b : d+56=56*56) (c : 2*e=n*d) (f : 3*t=e) :
    n=5187000 ∧ d=3080 ∧ e=7987980000 ∧ t=2662660000 := by
  have u : d=3080 := by omega
  rw [u] at c
  omega
theorem zero (p c : Nat) (h : c=10*p) : c=0 ↔ p=0 := by omega

-- audit
#print axioms forced
#print axioms counts
#print axioms zero
end Study461
