import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S766
theorem localBound (d g k Q : Nat) (a : 12 ≤ d) (b : g ≤ d)
    (c : d+12*(d-g) ≤ k) (t : 22*g ≤ Q+132) :
    792 ≤ 11*k+5*Q := by omega
theorem total (x y K L Q M : Nat) (a : 72*x ≤ K)
    (b : 792*y ≤ 11*L+5*Q) (c : Q ≤ M) :
    792*(x+y) ≤ 11*(K+L)+5*M := by omega
#print axioms localBound
#print axioms total
end S766
