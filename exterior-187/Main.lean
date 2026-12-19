import Std
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace Exterior187
theorem project (v a b c : Int) (h : c + 2*b - 55*a - 56*v = 0) :
    let w := 56*v-b-a
    let aw := 56*a-c-b
    let z := 56*v-w
    let az := 56*a-aw
    let bz := 56*b-aw*(-1)
    aw = -w ∧ bz+8*az = 7*(az+8*z) ∧
    7*az-bz = -8*(7*z-az) ∧
    15*w+(az+8*z)+(7*z-az) = 840*v := by
  dsimp
  exact ⟨by omega, by omega, by omega, by omega⟩
#print axioms project
end Exterior187
