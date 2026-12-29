import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S761
def val (k d : Nat) := 3364+k*(k+2*d)
theorem grid : ∀ i : Fin 6, ∀ j : Fin 33,
    2414+59*(2*i.val)+58*(2*j.val) ≤ val (2*j.val) (2*i.val) := by decide +kernel
theorem push (k d z R : Nat) (p : z < k) (a : k+2*d ≤ 58)
    (b : 3306+k+z*(k+2*d) ≤ R+57*d+58*z) :
    val k d ≤ R+59*d+58*k := by
  have e := Nat.mul_le_mul_left (k-(z+1)) a
  rw [Nat.sub_mul,Nat.sub_mul, Nat.add_mul, Nat.add_mul] at e
  have g := Nat.mul_le_mul_right (k+2*d) (show z+1 ≤ k by omega)
  rw [Nat.add_mul] at g
  unfold val
  omega
#print axioms grid
#print axioms push
end S761
