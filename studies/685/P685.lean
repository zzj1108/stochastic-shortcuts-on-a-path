import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S685
theorem combined (u v a b x y : Nat)
    (l : 57 ≤ v+x+a) (r : 57 ≤ u+y+b) :
    57 ≤ u+x+a ∨ 57 ≤ v+y+b := by omega
def separated (a b : Nat) : Prop :=
  3249*a*b ≤ 64*(3250-a)*(3250-b)
theorem cap (a b m n : Nat) (h : separated a b)
    (x : m ≤ a) (y : n ≤ b)
    (z : 64*(3250-m)*(3250-n) < 3249*m*n) : False := by
  have p := Nat.mul_le_mul (Nat.mul_le_mul_left 3249 x) y
  have q := Nat.mul_le_mul
    (show 64*(3250-a) ≤ 64*(3250-m) by omega)
    (show 3250-b ≤ 3250-n by omega)
  unfold separated at h
  omega
theorem partition (a b : Nat) (h : separated a b)
    (x : 663 ≤ a) (y : a ≤ 1988) (s : 2651 ≤ a+b) : False :=
  cap a b 663 663 h x (by omega) (by decide)
theorem giant (a b : Nat) (h : separated a b)
    (s : 2651 ≤ a+b) (p : 1326 ≤ b) : a ≤ 14 := by
  have t1 : a ≤ 90 := Nat.le_of_not_gt fun x =>
    cap a b 91 1326 h x p (by decide)
  have t2 : a ≤ 17 := Nat.le_of_not_gt fun x =>
    cap a b 18 2561 h x (by omega) (by decide)
  exact Nat.le_of_not_gt fun x =>
    cap a b 15 2634 h x (by omega) (by decide)
theorem floorSize (w a c : Nat) (minor : a ≤ 14)
    (r : 614 ≤ c) (bound : c ≤ w+a) : 600 ≤ w := by omega
#print axioms combined
#print axioms cap
#print axioms partition
#print axioms giant
#print axioms floorSize
end S685
