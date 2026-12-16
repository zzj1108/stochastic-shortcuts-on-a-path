import HubCost
import Mathlib.Analysis.Calculus.Deriv.Slope
set_option autoImplicit false
set_option maxHeartbeats 6000000
namespace LimitPath
noncomputable section
open Filter Topology
variable {a x y z p : ℝ}
theorem outer_mem (o : Ordered4 a x y z) : triple a x y z∈box 3 := by
  obtain ⟨h,i,j,k,l⟩:=o
  apply mem_of_valid
  intro n
  have w : n=0 ∨ n=1 ∨ n=2 := by omega
  rcases w with rfl|rfl|rfl <;> simp only [triple0,triple1,triple2,valid] <;>
    exact ⟨by linarith,by linarith,by linarith⟩

theorem any_cost (o : Ordered4 a x y z) (p : ℝ) :
    energy (triple a x y z) p=area base+p*orderedCost p a x y z := by
  rw [outer_cost o];simp only [starC,Bool.false_eq_true,if_false,orderedCost];ring

def drift (a b t : ℝ) := a+t*b
@[simp] theorem at_zero (a b : ℝ) : drift a b 0=a:=by simp [drift]
theorem driftD (a b : ℝ) : HasDerivAt (drift a b) b 0 := by
  unfold drift;simpa only [one_mul] using ((hasDerivAt_id' (0:ℝ)).mul_const b).const_add a

theorem drift_le {v w : ℝ} (h : a≤x) (f : a=x → v≤w) :
    ∀ᶠ t in 𝓝[>] (0:ℝ),drift a v t≤drift x w t := by
  rcases h.eq_or_lt with e|e
  · filter_upwards [self_mem_nhdsWithin] with t ht
    have g : 0<t:=ht
    unfold drift
    linarith only [e,mul_le_mul_of_nonneg_left (f e) g.le]
  have k : Tendsto (fun t=>drift x w t-drift a v t) (𝓝[>] 0) (𝓝 (x-a)) := by
    simpa only [at_zero] using (((driftD x w).continuousAt.tendsto.sub
      (driftD a v).continuousAt.tendsto).mono_left (nhdsWithin_le_nhds (s:=Set.Ioi 0)))
  filter_upwards [k.eventually_const_lt (sub_pos.mpr e)] with t ht
  exact (sub_pos.mp ht).le

theorem variation_hub (hp : 0<p) (o : Ordered4 a x y z) (u : Best (triple a x y z) p)
    (b c d e : ℝ) (v0 : 0=a → 0≤b) (v1 : a=x → b≤c) (v2 : x=y → c≤d)
    (v3 : y=z → d≤e) (v4 : z=1 → e≤0) :
    0≤ga p a x y z*b+gx p a x y z*c+gy p a x y z*d+gz p a x y z*e := by
  let F := fun t=>orderedCost p (drift a b t) (drift x c t) (drift y d t) (drift z e t)
  have m : ∀ᶠ t in 𝓝[>] (0:ℝ), F 0≤F t := by
    obtain ⟨ha,hx,hy,hz,ht⟩:=o
    filter_upwards [drift_le ha v0,drift_le hx v1,drift_le hy v2,drift_le hz v3,
      drift_le ht v4] with t t0 t1 t2 t3 t4
    have h : Ordered4 (drift a b t) (drift x c t) (drift y d t) (drift z e t) :=
      ⟨by simpa [drift] using t0,t1,t2,t3,by simpa [drift] using t4⟩
    have g:=u.2 _ (outer_mem h)
    rw [any_cost ⟨ha,hx,hy,hz,ht⟩,any_cost h] at g
    simp only [F,at_zero]
    exact le_of_mul_le_mul_left (le_of_add_le_add_left g) hp
  have w:=driftD a b
  have r:=driftD x c
  have l:=driftD y d
  have s:=driftD z e
  have t1:=(deriv_part w r).add ((deriv_part w l).const_mul (1-p))
  have t2:=t1.add ((deriv_part w s).const_mul ((1-p)^2))
  have t3:=t2.add ((deriv_part r l).const_mul p)
  have t4:=t3.add ((deriv_part r s).const_mul (p*(1-p)))
  have g1:=(t4.add ((deriv_part l s).const_mul p)).tendsto_slope_zero_right
  have t:=ge_of_tendsto g1 (b:=0) (by
    filter_upwards [m,show ∀ᶠ v in 𝓝[>] (0:ℝ), 0<v from self_mem_nhdsWithin] with v hv h
    have i : 0<v:=h
    change 0≤v⁻¹ • (F (0+v)-F 0)
    rw [zero_add,smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr i.le) (sub_nonneg.mpr hv))
  simp only [at_zero] at t
  unfold ga gx gy gz
  linarith only [t]
#print axioms variation_hub
end
end LimitPath
