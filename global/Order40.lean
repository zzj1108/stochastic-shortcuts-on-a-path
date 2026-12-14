import Path
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 0
noncomputable section
namespace Reentry.Pair40
open Path

def A : Profile := ⟨10881,15805,6289⟩
def B : Profile := ⟨10746,15862,6283⟩

theorem realA : feasible 40 A := by
  refine ⟨(5,23),(5,34),(14,34),by unfold legal admissible;decide,?_⟩
  decide +kernel
theorem realB : feasible 40 B := by
  refine ⟨(5,23),(5,34),(15,34),by unfold legal admissible;decide,?_⟩
  decide +kernel

theorem difference (p : ℝ) :
    A.gain p-B.gain p=3*p*(11*p-9)*(6*p-5) := by
  norm_num [A,B,Profile.gain];ring

theorem pair :
    B.gain (4/5)<A.gain (4/5) ∧ A.gain (19/23)<B.gain (19/23) ∧ B.gain (17/20)<A.gain (17/20) := by
  norm_num [A,B,Profile.gain]

#print axioms realA
#print axioms realB
#print axioms difference
#print axioms pair
end Reentry.Pair40
