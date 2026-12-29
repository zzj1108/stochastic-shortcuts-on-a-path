import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S732
theorem point (l z g f r : Nat)
    (h : (if l=0 then 0 else 1)+z=g+1)
    (c : r ≤ 2*l+3*z+f) :
    r-4 ≤ 2*(l-2)+3*g+f := by split at h <;> omega
theorem total (b s u g tail excess E : Nat)
    (a : b=s+u+g) (c : tail ≤ 2*excess+3*g+E)
    (p : 2*excess+E ≤ 4*u) : tail+g ≤ 4*(b-s) := by omega
#print axioms point
#print axioms total
end S732
