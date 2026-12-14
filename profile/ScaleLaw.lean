import Dispersion
import Relative
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace LimitPath
noncomputable section
variable {u : Trio} {p a c : ℝ} {n : ℕ} {v : Plan n 3}

theorem cubic (hp : Prob p) (hu : Best u p) :
    9/2000*p^3 ≤ refCost p-energy u p ∧
    (1-p)^2*(refCost p-energy u p) ≤ 6*p^3*(2-p)^2 := by
  have h := mul_le_mul_of_nonneg_left (lower_cost hu.1 hp).1 (sq_nonneg (1-p))
  have m := mul_nonneg hp.1 (sq_nonneg ((1-p)^2*R u-12*p*(2-p)))
  exact ⟨by linarith only [advantage hp hu],by linarith only [h,m]⟩

def Close (u : Trio) (p : ℝ) :=
  u∈box 3 ∧ energy u p+9/4000*p^3 ≤ refCost p

theorem tolerant (h : 0<p) (g : p≤1) (hu : Close u p) :
    3*p/4000 ≤ diam u ∧ diam u≤R u ∧ (1-p)^2*R u < 48*p := by
  have a := hu.2
  obtain ⟨x,y⟩ := lower_cost hu.1 ⟨h.le,g⟩
  have z : 0≤diam u := (delta_nn (u 0) (u 1)).trans (le_max_left _ _)
  refine ⟨?_,diam_le u,?_⟩
  · apply le_of_mul_le_mul_left _ (by positivity : 0<p^2)
    linarith only [a,y,mul_nonneg (show 0≤p^3 by positivity) z]
  · by_contra! j
    have r := mul_le_mul_of_nonneg_right j (mul_nonneg h.le (R_nn u))
    linarith only [r,x,a,show 0<p^3 by positivity,mul_nonneg (show 0≤p^3 by positivity) (R_nn u)]

theorem discrete_close (hn : 5≤n) (hp : Prob p) (hv : Near v p 0)
    (size : 20000 ≤ (n:ℝ)*p^2) : Close (draw v) p := by
  have x := scaled_transfer (r:=2) (by norm_num : 3≤2*2) hn hp hv
    (trial_mem (by linarith [hp.1] : 0≤p/10) (by linarith [hp.2]))
  have e : 45*p/(n:ℝ) ≤ 9/4000*p^3 := by
    apply (div_le_iff₀ (by exact_mod_cast (by omega : 0<n) : (0:ℝ)<n)).mpr
    linarith only [mul_le_mul_of_nonneg_left size hp.1]
  norm_num at x
  have eq : 3*p*15/(n:ℝ)=45*p/n := by ring
  exact ⟨drawn hv.1,by linarith only [e,x,eq,improvement hp]⟩

theorem grid_spread (hn : 5≤n) (h : 0<p) (g : p≤1) (hv : Near v p 0)
    (size : 20000 ≤ (n:ℝ)*p^2) :
    3*p/4000 ≤ diam (draw v) ∧ diam (draw v)≤R (draw v) ∧ (1-p)^2*R (draw v) < 48*p :=
  tolerant h g (discrete_close hn ⟨h.le,g⟩ hv size)

theorem common_bound (ha : 0<a) (hac : a<c) (hc : c≤1)
    (x : Best u a) (z : Best u c) : c*(1-a)^2 < 32000*a := by
  obtain ⟨_,m,t⟩ := spread ha (hac.le.trans hc) x
  have l := (spread (ha.trans hac) hc z).1
  linarith only [mul_le_mul_of_nonneg_left (l.trans m) (sq_nonneg (1-a)),t]

theorem grid_common_bound (hn : 5≤n) (ha : 0<a) (hac : a<c) (hc : c≤1)
    (x : Near v a 0) (z : Near v c 0) (size : 20000 ≤ (n:ℝ)*a^2) :
    c*(1-a)^2 < 64000*a := by
  obtain ⟨_,m,t⟩ := grid_spread hn ha (hac.le.trans hc) x size
  have l := (grid_spread hn (ha.trans hac) hc z (size.trans
    (mul_le_mul_of_nonneg_left (by nlinarith : a^2≤c^2) (Nat.cast_nonneg _)))).1
  linarith only [mul_le_mul_of_nonneg_left (l.trans m) (sq_nonneg (1-a)),t]

theorem excludes_return {b d : ℝ} (ha : 0<a) (hab : a<b) (hbc : b<c) (hc : c≤1)
    (far : 32000*a≤c*(1-a)^2) : ¬ Pattern 3 a b c d ∧ ¬ Asymptotic 3 a b c d := by
  have z : ¬ Pattern 3 a b c d := by
    rintro ⟨w,_,x,y,_⟩
    exact not_lt_of_ge far (common_bound ha (hab.trans hbc) hc x y)
  exact ⟨z,fun h=>z ((iff_limit 3 d ⟨by linarith,by linarith⟩
    ⟨by linarith,by linarith⟩ ⟨by linarith,hc⟩).mpr h)⟩
#print axioms cubic
#print axioms tolerant
#print axioms grid_spread
#print axioms common_bound
#print axioms grid_common_bound
#print axioms excludes_return
end
end LimitPath
