import Polynomial30
import Separation30
set_option autoImplicit false
set_option maxHeartbeats 8000000
namespace LimitPath
noncomputable section
open Filter Topology

variable {p : ℝ}

/-- A common rational enclosure centre for the entire switch window. -/
def witness30 : Output4 :=
  (200974871425127/10^15,684668240886958/10^15,786523356201462/10^15,858560979759957/10^15)

theorem witness_mem30 : Block30 witness30 := by norm_num [Block30,Cell30,witness30]

theorem small_residual30 (h : Window30 p) : dist30 witness30 (free30 p witness30) ≤ 1/(4*10^12) := by
  obtain ⟨l,r⟩:=h
  have m:=mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr r)
  have v:=sq_nonneg (p-lowCut)
  have w:=sq_nonneg (p-highCut)
  unfold lowCut highCut at *
  simp only [near30,witness30,free30,ga,gx,gy,gz,gl,gr,abs_le]
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> linarith only [l,r,m,v,w]

theorem enclose30 (h : Window30 p) : dist30 witness30 (site30 p) ≤ 1/10^12 := by
  linarith only [residual30 (window_range30 h) witness_mem30,small_residual30 h]

theorem decimals30 (h : Window30 p) :
    |hub30 p-2009748714/10^10|<1/(2*10^10) ∧ |low30 p-6846682409/10^10|<1/(2*10^10) ∧
    |mid30 p-7865233562/10^10|<1/(2*10^10) ∧ |high30 p-8585609798/10^10|<1/(2*10^10) ∧
    |spacing30 p-720376236/10^10|<1/(2*10^10) := by
  have k:=near30.mp (enclose30 h)
  simp only [witness30,abs_le] at k
  unfold spacing30 hub30 low30 mid30 high30
  simp only [abs_lt]
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> linarith only [k]

#print axioms small_residual30
#print axioms enclose30
#print axioms decimals30
end
end LimitPath
