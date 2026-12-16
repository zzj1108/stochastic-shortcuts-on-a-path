import Localize19
set_option autoImplicit false
set_option maxHeartbeats 26000000
set_option maxRecDepth 8192
namespace LimitPath
noncomputable section

theorem absProd19 {x y a b : ℝ} (u : |x|≤a) (v : |y|≤b) : |x*y|≤a*b := by
 rw [abs_mul]
 exact mul_le_mul u v (abs_nonneg _) ((abs_nonneg _).trans u)
theorem widths19 {a b c d p r : ℝ} (g : region19 a b c d) (hp : prob16 p) (hr : prob16 r) :
 |a-174771/1000000|≤15/1000 ∧ |b-281289/1000000|≤15/1000 ∧
 |c-681191/1000000|≤15/1000 ∧ |d-832689/1000000|≤15/1000 ∧
 |p-1/4|≤1/100 ∧ |r-1/4|≤1/100 := by
 obtain ⟨x,y,z,t,_⟩:=g
 refine ⟨x,y,z,t,?_,?_⟩ <;> rw [abs_le] <;> constructor <;> linarith [hp.1,hp.2,hr.1,hr.2]
def size19 (x y z t : ℝ) := max (max |x| |y|) (max |z| |t|)
theorem sizes19 (x y z t : ℝ) :
 |x|≤size19 x y z t ∧ |y|≤size19 x y z t ∧ |z|≤size19 x y z t ∧ |t|≤size19 x y z t := by
 unfold size19
 exact ⟨(le_max_left _ _).trans (le_max_left _ _),(le_max_right _ _).trans (le_max_left _ _),
   (le_max_left _ _).trans (le_max_right _ _),(le_max_right _ _).trans (le_max_right _ _)⟩
end
end LimitPath
