import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S734
theorem cross (q a r p b s : Nat) (x : 57 ≤ q+b+s)
    (y : 57 ≤ p+a+r) : 57 ≤ q+a+r ∨ 57 ≤ p+b+s := by omega
theorem centre (q k : Nat) (p : k ≤ 56) (h : q < 57-k) :
    k < 57-q := by omega
#print axioms cross
#print axioms centre
end S734
