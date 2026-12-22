import Std
namespace Study536

theorem residual : 52-2=50 ∧ 54-50=4 ∧ 5-4=1 ∧
    56+275-4-2-270=55 ∧ 56+1-2-54=1 := by decide
theorem unit (k : Int) (l : -1≤k) (u : k≤1)
    (p : k= -1 → (55:Int)+55=0) : k=0 ∨ k=1 := by omega
theorem count (m r d : Nat) (h : 55*m=275) (n : d+1=m)
    (p : r+d=275) : m=5 ∧ d=4 ∧ r=271 := by omega

-- audit
#print axioms residual
#print axioms unit
#print axioms count
end Study536
