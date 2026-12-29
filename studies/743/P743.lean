import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S743
theorem connected (a b : Nat) (x : 485 ≤ a) (y : 1012 ≤ b)
    (h : 13225*(a*b) ≤ 225*((3250-a)*(3250-b))) : False := by
  have c := Nat.mul_le_mul x y
  have d := Nat.mul_le_mul (show 3250-a ≤ 2765 by omega) (show 3250-b ≤ 2238 by omega)
  omega
theorem rows (s j x h R : Nat) (p : x ≤ 150) (q : h ≤ j)
    (l : 1227 ≤ R) (u : R ≤ s+x+h) :
    1077 ≤ s+j ∧ s+j-1077=(150-x)+(j-h)+(s+x+h-1227) ∧
    (s+j=1077 → x=150 ∧ h=j ∧ R=1227) := by omega
#print axioms connected
#print axioms rows
end S743
