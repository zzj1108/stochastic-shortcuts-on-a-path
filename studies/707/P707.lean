import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S707
theorem point (b k : Nat) (h : b ≤ k) (o : b%2=1)
    (e : k%2=0) : b+1 ≤ k := by omega
theorem budget (w b t c e : Nat)
    (h : w*b ≤ c) (q : w*(b+1) ≤ c+2*e)
    (edges : t=c+e) : w*b+(w+1)/2 ≤ t := by
  rw [Nat.mul_add,Nat.mul_one] at q
  omega
theorem collision (w b t c e : Nat)
    (p : w*b ≤ c) (q : w*(b+1) ≤ c+2*e)
    (edges : t=c+e) (nonempty : 0 < w)
    (recover : c=w*b → e=0) : 2*(w*b)+w < 2*t := by
  rw [Nat.mul_add,Nat.mul_one] at q
  omega
#print axioms point
#print axioms budget
#print axioms collision
end S707
