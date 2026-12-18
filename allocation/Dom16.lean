import Locate16
set_option autoImplicit false
set_option maxHeartbeats 12000000
namespace LimitPath
noncomputable section
open intervalIntegral
variable {a b c d s x y : ℝ} {m : D}

variable {i j k l : ℝ}

def CoreBest16 (a b c d : ℝ) :=
  region16 a b c d ∧ ∀ i j k l, region16 i j k l → quart16 a b c d≤quart16 i j k l

def band16 (z : ℝ) := Set.Icc (z-1/1000) (z+1/1000)
theorem inbox16 (z t : ℝ) : t∈band16 z ↔ around16 z t := by
  rw [band16,Set.mem_Icc,around16,abs_le]
  constructor <;> intro g <;> constructor <;> linarith


end
end LimitPath
