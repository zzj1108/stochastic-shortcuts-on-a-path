import Std
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace Exterior188
theorem transfer (r c : Int) (h : r = 7*c+1) : 8*r-8 = 56*c := by omega
theorem gram (d r : Int) (h : r = 49*d+8) :
    64*r - 8*57 - 8*57 + 400 = 56*56*d := by omega
theorem minimal (m z : Int) (h : -m = 56*z) : 56 ∣ m := by
  exact ⟨-z, by omega⟩
#print axioms transfer
#print axioms gram
#print axioms minimal
end Exterior188
