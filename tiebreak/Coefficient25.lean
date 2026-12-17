import Expansion25
set_option autoImplicit false
set_option maxHeartbeats 6000000
namespace LimitPath
noncomputable section
variable {a b c x y z t p r : ℝ} {u v : Trio}
variable {h q s d : ℝ} {i j k : Fin 3}
variable {w : Bool}
open Filter Topology


def short25 := (65+23*τ)/28*V^2
def long25 := (61-23*τ)/28*V^2

theorem signs25 : 0<long25 ∧ long25<short25 := by
  have f:=tau_bounds
  have h0:=pow_pos param.2.2.2.2.1 2
  exact ⟨mul_pos (by linarith) h0,mul_lt_mul_of_pos_right (by linarith) h0⟩

theorem short_coeff25 : R25 0 0 (-V/2) V=short25 := by
  have z : -V/2≤V:=by linarith [param.2.2.2.2.1]
  rw [R25,min_eq_left z,max_eq_right z,abs_of_nonpos (sub_nonpos.mpr z)]
  unfold P25 C25 D25 L25 K25 short25 aa bb V
  ring

theorem long_coeff25 : R25 0 0 (V/2) (-V)=long25 := by
  have z : -V≤V/2:=by linarith [param.2.2.2.2.1]
  rw [R25,min_eq_right z,max_eq_left z,abs_of_nonneg (sub_nonneg.mpr z)]
  unfold P25 C25 D25 L25 K25 long25 aa bb V
  ring

def base25 (p : ℝ) := refCost p-3*W/4*p^3
def norm25 (u : Trio) (p : ℝ) := (energy u p-base25 p)/p^4

theorem base_bound25 (hp : SmallP p) (h0 : norm25 u p≤10) : energy u p≤refCost p := by
  have v0 : 1/5<W := by unfold W;linarith [tau_bounds]
  have f : 10*p≤3*W/4:=by linarith [hp.2]
  have g:=(div_le_iff₀ (pow_pos hp.1 4)).mp h0
  unfold base25 at g
  linarith only [g,mul_le_mul_of_nonneg_right f (pow_nonneg hp.1.le 3)]

theorem bound25 (hp : SmallP p) (h0 : layout25 p a x y∈box 3)
    (k : norm25 (layout25 p a x y) p≤10)
    (q0 : t=1 ∨ t= -1) (e : |x-y|=t*(y-x)) :
    E25 a x y t≤8000000*p := by
  have k0:=scaled_error hp (cheap_local24 hp h0 (base_bound25 hp k))
  rw [lead25 hp.1.le,exact25 q0 e] at k0
  have g:=(div_le_iff₀ (pow_pos hp.1 4)).mp k
  unfold base25 at g
  apply le_of_mul_le_mul_left _ (pow_pos hp.1 3)
  linarith only [g,abs_le.mp k0,pow_pos hp.1 4]

theorem uniform25 (he : 0<r) (t : ℝ) :
    ∀ᶠ p : ℝ in 𝓝[>] 0, ∀ a x y, E25 a x y t≤8000000*p →
    |R25 p a x y-R25 0 0 (-(t*V/2)) (t*V)|<r := by
  obtain ⟨d,hd,hh⟩:=Metric.continuousAt_iff.mp
    (cont25.continuousAt (x:=(0,0,-(t*V/2),t*V))) r he
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds hd),eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds (show 0<d^2/16000000 by positivity))] with p hp h1 h2
  change 0<p at hp
  change p<d at h1
  change p<d^2/16000000 at h2
  intro a x y g
  have m:=dist25 a x y t
  have b (z : ℝ) (k0 : z^2<d^2) : |z|<d :=
    (sq_lt_sq.mp k0).trans_eq (abs_of_pos hd)
  have l : dist (p,a,x,y) ((0,0,-(t*V/2),t*V) : ℝ × ℝ × ℝ × ℝ)<d := by
    simp only [Prod.dist_eq,Real.dist_eq,sub_zero,abs_of_pos hp,max_lt_iff,sub_neg_eq_add]
    exact ⟨h1,b _ (by nlinarith only [m,g,h2,sq_nonneg (x+t*V/2),sq_nonneg (y-t*V)]),
      b _ (by nlinarith only [m,g,h2,sq_nonneg a,sq_nonneg (y-t*V)]),
      b _ (by nlinarith only [m,g,h2,sq_nonneg a,sq_nonneg (x+t*V/2)])⟩
  simpa only [Real.dist_eq] using hh l

#print axioms uniform25
#print axioms short_coeff25
#print axioms long_coeff25
end
end LimitPath
