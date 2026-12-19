import Std
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace Exterior199
theorem budget (m p q : Nat) (u : 18+m+p+q ≤ 27)
    (v : 6 ≤ q) (w : 27 ≤ 21+2*m+p) :
    m=3 ∧ p=0 ∧ q=6 := by omega
theorem hits (a b c d : Nat) (n : a+b+c+d=7)
    (h : b+2*c+3*d=9) (e : c+3*d=2) :
    a=0 ∧ b=5 ∧ c=2 ∧ d=0 := by omega
#print axioms budget
#print axioms hits
end Exterior199
