import Select30
set_option autoImplicit false
set_option maxHeartbeats 8000000
namespace LimitPath
noncomputable section
open Filter Topology

variable {p b l m n : ℝ}

def value30 (p : ℝ) := orderedCost p (hub30 p) (low30 p) (mid30 p) (high30 p)
def loss30 (p b l m n : ℝ) := penalty30 (hub30 p) (low30 p) (mid30 p) (high30 p) b l m n

theorem outer_growth30 (hp : Range30 p) (o : Ordered4 b l m n) :
    value30 p+loss30 p b l m n ≤ orderedCost p b l m n := by
  have e:=growth30 hp (region30 hp) (interior30 hp) (critical30 hp) o
  exact (add_comm ..).trans_le (le_sub_iff_add_le.mp e)

theorem loss_nn30 (p b l m n : ℝ) : 0≤loss30 p b l m n := by
  unfold loss30 penalty30;positivity

theorem loss_zero30 (h : loss30 p b l m n ≤ 0) :
    hub30 p=b ∧ low30 p=l ∧ mid30 p=m ∧ high30 p=n := by
  unfold loss30 penalty30 at h
  have e (x y : ℝ) (g : (y-x)^2≤0) : x=y := by nlinarith only [g]
  refine ⟨e _ _ ?_,e _ _ ?_,e _ _ ?_,e _ _ ?_⟩ <;>
    linarith only [h,sq_nonneg (b-hub30 p),sq_nonneg (l-low30 p),
      sq_nonneg (m-mid30 p),sq_nonneg (n-high30 p)]

theorem trial30 (hp : Range30 p) : value30 p + 1/100 ≤ -35995/100000+3*p/20 := by
  have o : Ordered4 (1/5) (68/100) (79/100) (86/100) := by norm_num [Ordered4]
  have e:=outer_growth30 hp o
  have s:=loss_nn30 p (1/5) (68/100) (79/100) (86/100)
  unfold orderedCost part gain at e
  linarith only [e,s,sq_nonneg (p-1/4),hp.2]

/-- Split hubs include boundary coincidences. -/
theorem inner_loss30 (hp : Range30 p) (o : Ordered4 b l m n) :
    value30 p + 1/100 < starC true p p b l m n := by
  have t:=trial30 hp
  have j:=certLow true o
  obtain ⟨b0,bl,lm,mn,n1⟩:=o
  have f:=simple_part (b0.trans bl) (lm.trans mn) n1
  have g:=simple_part ((b0.trans bl).trans lm) mn n1
  have k : 0≤19/50-p := by linarith [hp.2]
  have u:=mul_le_mul_of_nonneg_left f.1 k
  have v:=mul_le_mul_of_nonneg_left g.2 k
  simp only [starC,if_true] at j ⊢
  linarith only [j,t,u,v,hp.1]

#print axioms outer_growth30
#print axioms inner_loss30
end
end LimitPath
