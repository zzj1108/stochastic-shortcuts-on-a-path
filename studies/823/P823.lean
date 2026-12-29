import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S823
theorem eliminate (r a b c w h l : Nat) (p : b ≤ c)
    (x : c*l+a*w ≤ r+b*h) (y : (b+c)*h ≤ (b+c)*l+2*(a*w)) :
    (c-b)*(h+l) ≤ 2*r := by
  rw [Nat.sub_mul]
  have u := Nat.mul_le_mul_right (h+l) p
  simp only [Nat.add_mul,Nat.mul_add] at x y u ⊢
  omega
theorem mixing (w h l cap : Nat) (a : w ≤ cap)
    (b : 65*h ≤ 65*l+455*w+w*w) :
    65*h ≤ 65*l+(455+cap)*w := by
  have t := Nat.mul_le_mul_right w a
  rw [Nat.add_mul]
  omega
#print axioms eliminate
#print axioms mixing
end S823
