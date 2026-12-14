import RareBlock
set_option autoImplicit false
set_option maxHeartbeats 2100000
open Filter Topology
noncomputable section
namespace PathLaw
theorem power_side {x y d : ℝ} (hx : 0<x) (hy : 0<y) (hd : 0≤d) :
    d*y^d*(x-y)≤x*(x^d-y^d) := by
  have h := Real.log_le_sub_one_of_pos (show 0<y/x by positivity)
  rw [Real.log_div hy.ne' hx.ne'] at h
  have v : 1-y/x ≤ Real.log (x/y) := by rw [Real.log_div hx.ne' hy.ne'];linarith
  have z := Real.add_one_le_exp (Real.log (x/y)*d)
  rw [← Real.rpow_def_of_pos (by positivity : 0<x/y),Real.div_rpow hx.le hy.le] at z
  have k : (1-y/x)*d+1≤x^d/y^d := by linarith only [z,mul_le_mul_of_nonneg_right v hd]
  have q := (le_div_iff₀ (by positivity : 0<y^d)).mp k
  have a := mul_le_mul_of_nonneg_left q hx.le
  have e : x*((1-y/x)*d+1)*y^d=x*y^d+d*y^d*(x-y) := by field_simp;ring
  linarith only [a,e]

theorem power_block {x y b q : ℝ} (hy : 0<y) (h : y≤x) (_hb : 0<b)
    (hd : b<1) (hq : 0<q) (qh : q*x≤y) :
    let D := x^(1-b)-y^(1-b)
    q*D≤(1-b)*((x-y)/x^b) ∧ q*((1-b)*((x-y)/y^b))≤D := by
  have hx := hy.trans_le h
  let d := 1-b
  have dp : 0<d := sub_pos.mpr hd
  have e := power_side hx hy dp.le
  have f := power_side hy hx dp.le
  have z : 0≤x^d-y^d := sub_nonneg.mpr (Real.rpow_le_rpow hy.le h dp.le)
  have eq (v : ℝ) (hv : 0<v) : v*(d*((x-y)/v^b))=d*v^d*(x-y) := by
    rw [show v^d=v/v^b by unfold d;rw [Real.rpow_sub hv,Real.rpow_one]];ring
  change q*(x^d-y^d)≤d*((x-y)/x^b) ∧ q*(d*((x-y)/y^b))≤x^d-y^d
  constructor
  · apply le_of_mul_le_mul_left _ hx
    rw [eq x hx]
    linarith only [f,mul_le_mul_of_nonneg_right qh z]
  · apply le_of_mul_le_mul_left _ hy
    rw [show y*(q*(d*((x-y)/y^b)))=q*(y*(d*((x-y)/y^b))) by ring,eq y hy]
    linarith only [mul_le_mul_of_nonneg_left e hq.le,mul_le_mul_of_nonneg_right qh z]

theorem block_growth {x y b q : ℝ} (hy : 0<y) (h : y≤x) (hb : 0<b)
    (hd : b<1) (hq : 0<q) (qh : q*x≤y) (g : y≤((1+q)/2)*x) :
    (q*(1-b)*((1-q)/2))*x^(1-b)≤x^(1-b)-y^(1-b) := by
  have hx := hy.trans_le h
  have u := (power_block hy h hb hd hq qh).2
  have qd : 0≤q*(1-b) := mul_nonneg hq.le (sub_nonneg.mpr hd.le)
  have l := div_le_div_of_nonneg_left (sub_nonneg.mpr h) (by positivity)
    (Real.rpow_le_rpow hy.le h hb.le)
  have j := div_le_div_of_nonneg_right (show (1-q)/2*x≤x-y by linarith)
    (by positivity : 0≤x^b)
  have a := mul_le_mul_of_nonneg_left (j.trans l) qd
  rw [Real.rpow_sub hx,Real.rpow_one] at *
  rw [mul_div_assoc ((1-q)/2) x (x^b)] at a
  linarith only [a,u]

theorem log_decay {d : ℝ} (hd : 0<d) :
    Tendsto (fun n : ℕ => Real.log n/(n:ℝ)^d) atTop (𝓝 0) := by
  have v := (tendsto_rpow_atTop hd).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have h := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp v).div_const d
  rw [zero_div] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  change Real.log ((n:ℝ)^d)/(n:ℝ)^d/d=_
  rw [Real.log_rpow (by positivity)]
  field_simp;ring

theorem block_decay {d : ℝ} (hd : 0<d) {ε : ℝ} (he : 0<ε) :
    ∀ᶠ n : ℕ in atTop, 2*blockErr (n.log2+1)≤ε*(2*(n:ℝ))^d := by
  let A := (8:ℝ)*2*64
  let B := 8*(2*(101*error)+2*(64+8))
  have ht := (log_decay hd).const_mul (A/Real.log 2)
  have hv := ((tendsto_rpow_atTop hd).comp (tendsto_natCast_atTop_atTop (R:=ℝ))).const_div_atTop B
  have hh := ht.add hv
  rw [mul_zero,zero_add] at hh
  filter_upwards [hh.eventually_lt_const he,eventually_gt_atTop 0] with n h hn
  have np : 0<(n:ℝ) := by exact_mod_cast hn
  have lp := Real.log_pos (by norm_num : (1:ℝ)<2)
  have lower : (2:ℝ)^n.log2≤n := by exact_mod_cast Nat.log2_self_le hn.ne'
  have lg := Real.log_le_log (by positivity) lower
  rw [Real.log_pow] at lg
  have g := (le_div_iff₀ lp).mpr lg
  change A/Real.log 2*(Real.log n/(n:ℝ)^d)+B/(n:ℝ)^d<ε at h
  rw [←mul_div_assoc,←add_div,div_mul_eq_mul_div,mul_div_assoc] at h
  have z := (div_lt_iff₀ (by positivity : 0<(n:ℝ)^d)).mp h
  have t := mul_le_mul_of_nonneg_right g (by unfold A;positivity : 0≤A)
  have l := mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow np.le (show (n:ℝ)≤2*n by linarith) hd.le) he.le
  unfold A B at z;unfold A at t
  unfold blockErr;push_cast
  linarith only [t,z,l]
end PathLaw
