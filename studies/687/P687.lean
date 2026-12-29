import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S687
def energy (s c : Nat) := 64*(3250*(s+3*c)-(s+c)^2)
def gap (s c k : Nat) := 3250*(57-k)-57*(s+c)
def upper (s c k : Nat) :=
  3250*energy s c/(energy s c+(gap s c k)^2)
theorem ratio (w p a : Nat) (pos : 0 < a)
    (le : w ≤ 3250) (h : w*a^2 ≤ (3250-w)*p) :
    w ≤ 3250*p/(p+a^2) := by
  have q := Nat.mul_le_mul_right p le
  have r : 0 < a^2 := Nat.pow_pos pos
  apply (Nat.le_div_iff_mul_le (show 0 < p+a^2 by omega)).mpr
  rw [Nat.mul_add]
  rw [Nat.sub_mul] at h
  omega
theorem twoStage (w s c k : Nat)
    (pos : 0 < gap s c k)
    (le : w ≤ 3250)
    (h : w*(gap s c k)^2 ≤ (3250-w)*energy s c) :
    w ≤ upper s c k := ratio w _ _ pos le h
theorem relax (w x y p q : Nat) (le : w ≤ 3250)
    (large : 0 < y) (a : y ≤ x) (b : p ≤ q)
    (h : w*x^2 ≤ (3250-w)*p) :
    w ≤ 3250*q/(q+y^2) := by
  have s := Nat.mul_le_mul_left w (Nat.mul_le_mul a a)
  have t := Nat.mul_le_mul_left (3250-w) b
  rw [Nat.pow_two] at h
  exact ratio _ _ _ large le (by rw [Nat.pow_two]; omega)
#print axioms ratio
#print axioms twoStage
#print axioms relax
end S687
