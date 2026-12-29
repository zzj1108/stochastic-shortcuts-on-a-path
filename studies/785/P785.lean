import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S785
theorem margin : 4*31329*10839=36714*36714+10382328 ∧
    4374*56=3024*81 ∧ 4374+3024=2800+4598 ∧
    177*177=31329 ∧ 2*177*79+8748=36714 ∧
    79*79+4598=10839 := by decide
theorem clear (x y : Int)
    (a : 0 ≤ (62658*x-36714*y)*(62658*x-36714*y))
    (b : 0 ≤ y*y) :
    0 ≤ 31329*(x*x)-36714*(x*y)+10839*(y*y) := by
  simp only [Int.sub_mul,Int.mul_sub,Int.mul_assoc,Int.mul_left_comm x 62658,
    Int.mul_left_comm y 62658,Int.mul_left_comm x 36714,Int.mul_left_comm y 36714,
    Int.mul_comm y x] at a
  omega
#print axioms margin
#print axioms clear
end S785
