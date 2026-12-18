import SpreadMain
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace LimitPath
noncomputable section
open intervalIntegral
def iv (a b : ℝ) (f : ℝ→ℝ) := ∫ x in a..b, f x
variable {a b r K Z : ℝ} {f g : ℝ→ℝ}
theorem iv_add (hf : Continuous f) (a m b : ℝ) :
    iv a b f=iv a m f+iv m b f :=
  (integral_add_adjacent_intervals (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)).symm
theorem iv_const (a b c : ℝ) : iv a b (fun _=>c)=(b-a)*c := by
  unfold iv;rw [integral_const,smul_eq_mul]

theorem iv_abs (h : a≤b) (hf : Continuous f) (t : ∀ x, a≤x → x≤b → |f x|≤K) :
    |iv a b f| ≤ (b-a)*K := by
  rw [← iv_const]
  exact (abs_integral_le_integral_abs h).trans (integral_mono_on h
    (hf.abs.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _) fun x hx=>t x hx.1 hx.2)

theorem trim (hf : Continuous f) (h : a≤b) (hr : 0≤r) (hk : 0≤K) (hz : 0≤Z)
    (p : ∀ x, a≤x → x≤b → |f x|≤K)
    (q : ∀ x, a+r≤x → x≤b-r → |f x|≤Z) :
    |iv a b f| ≤ 2*r*K+(b-a)*Z := by
  rcases le_total (a+r) (b-r) with v|v
  · have l := iv_abs (by linarith : a≤a+r) hf (K:=K) (by intro x hx hy;exact p x hx (by linarith))
    have m := iv_abs v hf q
    have t := iv_abs (by linarith : b-r≤b) hf (K:=K) (by intro x hx hy;exact p x (by linarith) hy)
    rw [iv_add hf a (a+r),iv_add hf (a+r) (b-r)]
    apply le_trans (abs_add_le _ _)
    linarith only [l,m,t,abs_add_le (iv (a+r) (b-r) f) (iv (b-r) b f),mul_nonneg hr hz]
  · exact (iv_abs h hf p).trans (by nlinarith [mul_nonneg (sub_nonneg.mpr h) hz])

theorem trimmed (hf : Continuous f) (hg : Continuous g) (h : a≤b) (hr : 0≤r) (hk : 0≤K)
    (hz : 0≤Z) (p : ∀ x, a≤x → x≤b → |f x-g x|≤K)
    (q : ∀ x, a+r≤x → x≤b-r → |f x-g x|≤Z) :
    |iv a b f-iv a b g| ≤ 2*r*K+(b-a)*Z := by
  have e : iv a b f-iv a b g=iv a b (fun x=>f x-g x) :=
    (integral_sub (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _)).symm
  rw [e]
  exact trim (hf.sub hg) h hr hk hz p q

theorem slice_err {c : ℝ} (hf : Continuous f) (h : a≤b) (hr : 0≤r)
    (p : ∀ x, |f x|≤4*r) (m : |c|≤2*r) (q : ∀ x, a+r≤x → x≤b-r → f x=c) :
    |iv a b f-(b-a)*c| ≤ 12*r^2 := by
  have t := trimmed hf (g:=fun _=>c) continuous_const h hr (by positivity : 0≤6*r)
    (le_refl (0:ℝ)) (by intro x _ _;linarith [abs_sub (f x) c,p x])
    (by intro x hx hy;rw [q x hx hy];simp)
  rw [iv_const] at t
  exact t.trans_eq (by ring)

theorem affine_iv (a b s t : ℝ) : iv a b (fun x=>s*x+t) =
    s*((b^2-a^2)/2)+(b-a)*t := by
  unfold iv
  rw [integral_add (f:=fun x:ℝ=>s*x) ((continuous_const.mul continuous_id).intervalIntegrable _ _)
    (continuous_const.intervalIntegrable _ _),integral_const_mul,integral_id,integral_const,smul_eq_mul]
end
end LimitPath
