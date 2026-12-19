import Std
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace Exterior196
theorem alternating (f : Nat → Int) (h : ∀ i, f i + f (i+1)=1) :
    ∀ i, f (2*i)=f 0 ∧ f (2*i+1)=1-f 0 := by
  intro i
  induction i with
  | zero => have a := h 0; change f 0 + f 1 = 1 at a; simp; omega
  | succ i ih =>
    have a := h (2*i+1)
    change f (2*i+1) + f (2*i+2) = 1 at a
    have b := h (2*i+2)
    rw [Nat.mul_succ]
    constructor <;> omega
theorem incompatible {I : Type} (pick : I → Bool) (x : I)
    (a : pick x = true) (b : pick x = false) : False := by simp [a] at b
theorem half (k n : Int) (hk : 0 < k) (h : k*n=k*56) : n=56 := by
  have a : k*(n-56)=0 := by rw [Int.mul_sub]; omega
  rcases Int.mul_eq_zero.mp a with e|e <;> omega
#print axioms alternating
#print axioms incompatible
#print axioms half
end Exterior196
