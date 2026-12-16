import Domain16
set_option autoImplicit false
set_option maxHeartbeats 12000000
namespace LimitPath
noncomputable section
open intervalIntegral
variable {a b c d s x y : ℝ} {m : D}

def fun16 (z : Points16) := quart16 z.1 z.2.1 z.2.2.1 z.2.2.2
theorem funCont16 : Continuous fun16 := by
  unfold fun16 quart16 lineS lineU twoPart16 part gain tollIn
  fun_prop

theorem core_exists16 : ∃ a b c d, CoreBest16 a b c d :=
  minimize16 fun16 funCont16

#print axioms core_exists16
end
end LimitPath
