import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S790
theorem cancel (c e : Int) :
    3250*(56*c-e+c*c)-3249*(c*c)=182000*c+c*c-3250*e := by omega
theorem saving (c : Int) :
    64*(c*(3250-c))-(182000+c)*c=c*(26000-65*c) := by
  simp only [Int.mul_sub,Int.add_mul,Int.mul_assoc,Int.mul_left_comm c 65]
  omega
def p (v u c : Nat) := v+(182000+c)*c+2*u*c
theorem monotone (v u c D : Nat) (a : c ≤ D) : p v u c ≤ p v u D := by
  have b := Nat.mul_le_mul (Nat.add_le_add_left a 182000) a
  have e := Nat.mul_le_mul_left (2*u) a
  unfold p
  omega
#print axioms cancel
#print axioms saving
#print axioms monotone
end S790
