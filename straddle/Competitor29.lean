import Growth29
set_option autoImplicit false
set_option maxHeartbeats 8000000
namespace LimitPath
noncomputable section
open Filter Topology

variable {p b l m n : ℝ}

def value29 (p : ℝ) := orderedCost p (hub29 p) (low29 p) (mid29 p) (high29 p)
def loss29 (p b l m n : ℝ) := penalty29 (hub29 p) (low29 p) (mid29 p) (high29 p) b l m n

theorem outer_eq29 (p b l m n : ℝ) :
    starC false p p b l m n = orderedCost p b l m n := by
  simp only [starC,Bool.false_eq_true,if_false,orderedCost]
  ring

theorem outer_growth29 (hp : Range29 p) (o : Ordered4 b l m n) :
    value29 p+loss29 p b l m n ≤ orderedCost p b l m n := by
  have e:=growth29 hp (region29 hp) (interior29 hp) (critical29 hp) o
  exact (add_comm ..).trans_le (le_sub_iff_add_le.mp e)

theorem loss_nn29 (p b l m n : ℝ) : 0≤loss29 p b l m n := by
  unfold loss29 penalty29;positivity

theorem loss_zero29 (h : loss29 p b l m n ≤ 0) :
    hub29 p=b ∧ low29 p=l ∧ mid29 p=m ∧ high29 p=n := by
  unfold loss29 penalty29 at h
  have e (x y : ℝ) (g : (y-x)^2≤0) : x=y := by nlinarith only [g]
  refine ⟨e _ _ ?_,e _ _ ?_,e _ _ ?_,e _ _ ?_⟩ <;>
    linarith only [h,sq_nonneg (b-hub29 p),sq_nonneg (l-low29 p),
      sq_nonneg (m-mid29 p),sq_nonneg (n-high29 p)]

theorem trial29 (hp : Range29 p) : value29 p ≤ -91/250 := by
  have o : Ordered4 (1/5) (4/5) (4/5) (4/5) := by norm_num [Ordered4]
  have e:=outer_growth29 hp o
  have s:=loss_nn29 p (1/5) (4/5) (4/5) (4/5)
  have q : (7/8:ℝ)^2 ≤ (1-p)^2 := by
    exact pow_le_pow_left₀ (by norm_num) (by linarith [hp.2]) 2
  unfold orderedCost part gain at e
  linarith only [e,s,q,hp.2]

/-- Split hubs include boundary coincidences. -/
theorem inner_loss29 (hp : Range29 p) (o : Ordered4 b l m n) :
    value29 p + 1/250 < starC true p p b l m n := by
  have t:=trial29 hp
  have j:=certLow true o
  obtain ⟨b0,bl,lm,mn,n1⟩:=o
  have f:=simple_part (b0.trans bl) (lm.trans mn) n1
  have g:=simple_part ((b0.trans bl).trans lm) mn n1
  have k : 0≤19/50-p := by linarith [hp.2]
  have u:=mul_le_mul_of_nonneg_left f.1 k
  have v:=mul_le_mul_of_nonneg_left g.2 k
  simp only [starC,if_true] at j ⊢
  linarith only [j,t,u,v,hp.1]

#print axioms outer_growth29
#print axioms inner_loss29
end
end LimitPath
