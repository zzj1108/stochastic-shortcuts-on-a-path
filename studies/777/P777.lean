import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S777
theorem count (a n s t E H L : Nat)
    (e : E ≤ 2*s) (h : H ≤ 2*E) (l : L ≤ 2*s)
    (p : t ≤ 2*a+E+H+L) (u : 27*a ≤ 29*n) :
    t ≤ 2*a+8*s ∧ 27*t ≤ 58*n+216*s := by omega
theorem exception (q h : Nat) (p : 28 ≤ q+h) (a : h ≤ 1) :
    27 ≤ q := by omega
#print axioms count
#print axioms exception
end S777
