import Comparison
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000
noncomputable section
namespace Reentry
open Finset

namespace Pair26
open Path
def V : Profile := ⟨2861,4125,1632⟩
def W : Profile := ⟨2810,4159,1629⟩
set_option maxHeartbeats 0 in
theorem realV : feasible 26 V := by
  refine ⟨(3,15),(3,22),(9,22),by unfold legal admissible;decide,?_⟩
  decide +kernel
set_option maxHeartbeats 0 in
theorem realW : feasible 26 W := by
  refine ⟨(3,15),(3,22),(10,22),by unfold legal admissible;decide,?_⟩
  decide +kernel
theorem explicit (x : ℝ) : F V x-F W x=51-34*x+3*x^2 := by
  norm_num [F,V,W];ring
theorem twice : Flips V W := by
  apply flips_of (x:=3/2) (y:=3) (z:=12) (by norm_num) (by norm_num) (by norm_num)
  all_goals rw [explicit];norm_num
#print axioms realV
#print axioms realW
#print axioms twice
end Pair26
end Reentry
