import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S723
theorem tangent (m j : Int) :
    2*j*m ≤ m*(m-1)+j*(j+1) := by
  have a : 0 ≤ (m-j)*(m-j-1) := by
    by_cases b : m ≤ j
    · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    · exact Int.mul_nonneg (by omega) (by omega)
  rw [show m-j-1=m-(j+1) by omega,Int.sub_mul,Int.mul_sub,
    Int.mul_sub,Int.mul_add,Int.mul_one,Int.mul_comm m j] at a
  rw [Int.mul_sub,Int.mul_one,Int.mul_assoc]
  omega
theorem floor (u T B : Nat) (a : 6*T ≤ 3306+12*u)
    (b : 3364+2*u ≤ 2*B+T+116) (p : B%2=0) :
    1350 ≤ B := by omega
#print axioms tangent
#print axioms floor
end S723
