import Std
namespace Study464

theorem counts (u v : Nat) (a : u+v=3249) (b : 57+7*u=8*v) :
    u=1729 ∧ v=1520 ∧ 1+2*(u+v)+5180501=5187000 := by omega
theorem plane (t : Int) (h : t=7 ∨ t= -8) :
    0 < 1596*(3191-t)-3136*t*t ∧ 55*t*(1-t)-110*t= -3080 ∧
    (55*t+(1-t)=379 ∨ 55*t+(1-t)= -431) := by
  rcases h with e|e <;> subst t <;> decide
theorem split : 5180501+6499=5187000 := by decide

-- audit
#print axioms counts
#print axioms plane
#print axioms split
end Study464
