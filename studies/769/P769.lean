import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S769
theorem trim (w K E p : Nat) (a : w ≤ 24)
    (b : 2*K+E ≤ 2412+w*(w-1))
    (c : 792*w+5*E ≤ 11*K+5*(w*(w-1)))
    (d : 72*w+60*p ≤ K+10*E) (h : 72*w ≤ K+60*p) : w ≤ 22 := by
  by_cases t : w ≤ 22
  · exact t
  rcases show w=23 ∨ w=24 by omega with r|r <;> subst w <;> omega
#print axioms trim
end S769
