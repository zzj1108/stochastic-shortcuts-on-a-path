import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S675
theorem support (g a b c s : Nat)
    (first : g ≤ a) (second : g ≤ b) (sum : g ≤ c)
    (slots : a+b+c ≤ 2*s) : 3*g ≤ 2*s := by omega
theorem short (g a b c l t : Nat) (sm : a ≤ b) (ord : b ≤ c)
    (dist : g ≤ a+b+c) (deg : l=b+c)
    (size : t=a*b+a*c+b*c) :
    g ≤ 2*l ∧ l*(g-l) ≤ t := by
  have u := Nat.mul_le_mul_right l (show g-l ≤ a by omega)
  have e : a*l = a*b+a*c := by rw [deg,Nat.mul_add]
  rw [e] at u
  rw [Nat.mul_comm l]
  omega
theorem large (s g d l total : Nat) (hs : 3*g ≤ 2*s)
    (u : d ≤ s) (a : d*(s-d) + d*l ≤ total) :
    d*((3*g+1)/2-d+l) ≤ total := by
  have f := Nat.mul_le_mul_left d (show (3*g+1)/2-d ≤ s-d by omega)
  rw [Nat.mul_add]
  omega
theorem neighborCost (g d l cap : Nat)
    (b : (g-d)*(g-l)+l ≤ 2*cap) (a : l ≤ g) :
    (g-d-1)*(g-l) ≤ 2*cap-g := by
  rw [Nat.sub_mul,Nat.one_mul]
  omega
theorem capStep (t u v loss : Nat) (a : u ≤ t)
    (b : loss ≤ v) (j : v ≤ u) :
    u-v ≤ t-loss := by omega
#print axioms support
#print axioms short
#print axioms large
#print axioms neighborCost
#print axioms capStep
end S675
