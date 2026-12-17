import Budget23
import Scale23
import Compare17
set_option autoImplicit false
set_option maxHeartbeats 6000000
namespace LimitPath
noncomputable section
variable {a b c x y z t p r : ℝ} {u v : Trio}

def sample23 : Trial15 :=
  ⟨15/100,35/100,62/100,85/100,by norm_num [shortLeft,Ordered4]⟩

theorem sample_valid23 : Test23 sample23.plan := by
  refine ⟨sample23.valid,?_⟩
  obtain ⟨s,t0,f⟩:=sums17 sample23.h
  unfold Trial15.plan
  rw [s,t0,f,straight_area]
  norm_num [sample23,lineS,twoPart16,lineU,part,gain,tollIn]

theorem support_loss23 (hp : 0<p) (hq : p≤1) (h : u∈box 3) (g : Three23 u) :
    ∃ v∈box 3, energy v p+p^3/1000≤energy u p :=
  three_loss23 straight_area hp hq sample_valid23 h g

theorem cost_order23 (hp : 0<p) (hq : p≤1) (o : Best u p) :
    (∀ v∈box 3, Three23 v → energy u p+p^3/1000≤energy v p) ∧
    (∃ v∈box 3, Three23 v ∧ energy v p≤energy u p+96*p^3) := by
  refine ⟨?_,⟨constant23,anchor_three23.1,anchor_three23.2,cubic_upper23 hp hq o.1⟩⟩
  intro v h g
  obtain ⟨w,b,d⟩:=support_loss23 hp hq h g
  linarith only [o.2 w b,d]

/-- The endpoint packing persists for a whole sublevel set of the objective. -/
theorem packing23 (hp : 0<p) (hq : p≤1) (h : u∈box 3)
    (o : ∀ w∈box 3, energy u p≤energy w p+p^3/4000) : Four23 u (p/100000) := by
  by_contra k
  obtain ⟨v,g,t0,d⟩:=compress23 h (by positivity) k
  obtain ⟨w,b,c0⟩:=support_loss23 hp hq g t0
  rcases le_total (1/12) p with j|j
  · have m:=move v u (show Prob p from ⟨hp.le,hq⟩)
    norm_num only [Nat.cast_ofNat] at m
    linarith only [m,o w b,c0,mul_le_mul_of_nonneg_left d hp.le,
      mul_le_mul_of_nonneg_left j (sq_nonneg p),pow_pos hp 2]
  rcases le_total (S u) (60675/10^5) with s|s
  · obtain ⟨y,z⟩:=E_mid23 straight_area h g hp hq s d
    linarith only [o w b,o _ y,z,c0,pow_pos hp 3]
  · have f : 1415/10^4≤U u:=by
      linarith only [floor23 straight_area t0,(motion23 d).2,j]
    have a0 : Early23 last15.plan:=⟨last15.valid,witness17⟩
    obtain ⟨w0,g0,k0⟩:=high_S23 hp j a0 s f
    linarith only [k0,o w0 g0,pow_pos hp 3]

theorem sharp_packing23 (hp : 0<p) (hq : p≤1) (o : Best u p) :
    Four23 u (p/100000) ∧ ¬Four23 u (384*p) :=
  ⟨packing23 hp hq o.1 (fun w g=>(o.2 w g).trans (le_add_of_nonneg_right (by positivity))),
    packing_upper23 hp hq o⟩

#print axioms sample_valid23
#print axioms support_loss23
#print axioms cost_order23
#print axioms packing23
#print axioms sharp_packing23
end
end LimitPath
