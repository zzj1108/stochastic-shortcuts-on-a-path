import Std
namespace Study501

theorem loss (k : Nat) : 2*k≤k*k+k := by
  by_cases h : k=0
  · simp [h]
  have t := Nat.mul_le_mul_left k (show 1≤k by omega)
  omega
theorem entry (a b c d q : Int) (x : c≥ -a-b) (y : d≤ -1)
    (z : q=96+792*d-16*c) : q≤ -696+16*(a+b) := by omega
theorem cancel (a b x y z : Int) (l : x≤683-32*a) (r : y≤683-32*b)
    (t : z≤ -696+16*(a+b)) : x+y+2*z≤ -26 := by omega
theorem constants : 96*3080=667*439+2867 ∧ 96+15*213=683+16*163 := by decide

-- audit
#print axioms loss
#print axioms entry
#print axioms cancel
#print axioms constants
end Study501
