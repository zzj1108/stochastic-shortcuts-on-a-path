import Discrepancy
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
open Finset Filter Topology
namespace PathLaw
local notation "θ" => stepSize
def hitsLe (n : ℕ) (u b : ℝ) : ℝ := ∑ i ∈ range n, ind (Int.fract (u+i*θ)≤b)
theorem ind_mono {a b : Prop} [Decidable a] [Decidable b] (h : a → b) : ind a ≤ ind b := by
  unfold ind
  split_ifs <;> norm_num
  all_goals tauto

theorem closed_discrepancy (k n : ℕ) (hn : n≤2^k) (u b : ℝ) (hb : 0≤b) (hb' : b≤1) :
    |hitsLe n u b-n*b|≤16*k+2 := by
  rw [abs_le]
  have lower : hits n u b≤hitsLe n u b :=
    sum_le_sum fun i _ => ind_mono (fun h => le_of_lt h)
  refine ⟨by linarith [(abs_le.mp (discrepancy k n hn u b hb hb')).1],?_⟩
  rcases hb'.eq_or_lt with h|h
  · subst b
    have hi : hitsLe n u 1≤n := by
      calc
        _ ≤ ∑ _i ∈ range n, (1:ℝ) := by
          apply sum_le_sum
          intro i _
          unfold ind
          split <;> norm_num
        _ = _ := by simp
    linarith [Nat.cast_nonneg (α:=ℝ) k]
  · by_contra! hg
    let t := (hitsLe n u b-n*b-(16*k+2))/(n+1)
    have t0 : 0<t := div_pos (by linarith) (by positivity)
    let d := min (1-b) t
    have d0 : 0<d := lt_min (by linarith) t0
    have hd : d≤t := min_le_right _ _
    have dh : d≤1-b := min_le_left _ _
    have hi : hitsLe n u b≤hits n u (b+d) :=
      sum_le_sum fun i _ => ind_mono (fun hh => lt_of_le_of_lt hh (by linarith))
    have dd := (le_div_iff₀ (by positivity : 0<(n:ℝ)+1)).mp hd
    have bg := (abs_le.mp (discrepancy k n hn u (b+d) (by linarith) (by linarith))).2
    linarith

def phase (u : ℝ) (i : ℕ) :=
  let v := Int.fract (u+i*θ)
  4*min v (1-v)
theorem phase_range (u : ℝ) (i : ℕ) : 0≤phase u i ∧ phase u i≤2 := by
  let v := Int.fract (u+i*θ)
  have vp : 0≤v := Int.fract_nonneg _
  have vq : v<1 := Int.fract_lt_one _
  change 0≤4*min v (1-v) ∧ 4*min v (1-v)≤2
  rcases min_choice v (1-v) with h|h <;> constructor <;>
    linarith [min_le_left v (1-v),min_le_right v (1-v)]

def below (n : ℕ) (u y : ℝ) := ∑ i ∈ range n, ind (phase u i<y)
theorem phase_discrepancy (k n : ℕ) (hn : n≤2^k) (u y : ℝ) (hy : 0≤y) (ht : y≤2) :
    |below n u y-n*y/2|≤32*k+4 := by
  have a (i : ℕ) :
      ind (phase u i<y) = ind (Int.fract (u+i*θ)<y/4) +
         (1-ind (Int.fract (u+i*θ)≤1-y/4)) := by
    let v := Int.fract (u+i*θ)
    change ind (4*min v (1-v)<y) = ind (v<y/4) + (1-ind (v≤1-y/4))
    unfold ind
    rcases min_choice v (1-v) with h|h <;> split_ifs <;>
      linarith [min_le_left v (1-v),min_le_right v (1-v)]
  have he : below n u y = hits n u (y/4)+(n-hitsLe n u (1-y/4)) := by
    unfold below hits hitsLe
    simp only [a,sum_add_distrib,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,mul_one]
  have g := abs_le.mp (discrepancy k n hn u (y/4) (by linarith) (by linarith))
  have h := abs_le.mp (closed_discrepancy k n hn u (1-y/4) (by linarith) (by linarith))
  rw [abs_le]
  constructor <;> linarith

def zone (n : ℕ) (u a b : ℝ) := ∑ i ∈ range n, ind (a≤phase u i ∧ phase u i<b)
theorem zone_eq (n : ℕ) (u a b : ℝ) (h : a≤b) :
    zone n u a b = below n u b-below n u a := by
  unfold zone below
  rw [←sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  unfold ind
  by_cases l : phase u i<a
  · simp [l,l.trans_le h,not_le.mpr l]
  · simp [l,le_of_not_gt l]

theorem zone_discrepancy (k n : ℕ) (hn : n≤2^k) (u a b : ℝ)
    (ha : 0≤a) (hb : a≤b) (hc : b≤2) :
    |zone n u a b-n*((b-a)/2)|≤64*k+8 := by
  rw [zone_eq n u a b hb,abs_le]
  have g := abs_le.mp (phase_discrepancy k n hn u a ha (hb.trans hc))
  have h := abs_le.mp (phase_discrepancy k n hn u b (ha.trans hb) hc)
  constructor <;> linarith

theorem ratio_limit {f : ℕ → ℝ} {c A B : ℝ}
    (h : ∀ (k n : ℕ), n≤2^k → |f n-n*c|≤A*k+B) (ha : 0≤A) :
    Tendsto (fun n => f n/n) atTop (𝓝 c) := by
  have ht : Tendsto (fun n : ℕ => Real.log n/n) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have hb := (tendsto_natCast_atTop_atTop (R:=ℝ)).const_div_atTop (A+B)
  have hzero := (ht.const_mul (A/Real.log 2)).add hb
  rw [mul_zero,zero_add] at hzero
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [hzero.eventually_lt_const he, eventually_gt_atTop 0] with n hn np
  have nr : 0<(n:ℝ) := by exact_mod_cast np
  have lr := Real.log_pos (by norm_num : (1:ℝ)<2)
  have lower : (2:ℝ)^n.log2≤n := by exact_mod_cast Nat.log2_self_le np.ne'
  have lg := Real.log_le_log (by positivity) lower
  rw [Real.log_pow] at lg
  have bound := h (n.log2+1) n Nat.lt_log2_self.le
  rw [Nat.cast_add,Nat.cast_one] at bound
  rw [Real.dist_eq,show f n/(n:ℝ)-c=(f n-n*c)/(n:ℝ) by field_simp,abs_div,abs_of_pos nr]
  refine lt_of_le_of_lt ((div_le_div_of_nonneg_right bound nr.le).trans ?_) hn
  rw [←mul_div_assoc,←add_div]
  apply div_le_div_of_nonneg_right _ nr.le
  have g := (le_div_iff₀ lr).mpr lg
  rw [div_mul_eq_mul_div, mul_div_assoc]
  linarith only [mul_le_mul_of_nonneg_left g ha]

theorem phase_uniform (u a b : ℝ) (ha : 0≤a) (hb : a≤b) (hc : b≤2) :
    Tendsto (fun n : ℕ => zone n u a b / n) atTop (𝓝 ((b-a)/2)) :=
  ratio_limit (f:=fun n => zone n u a b) (A:=64) (B:=8)
    (fun k n hn => zone_discrepancy k n hn u a b ha hb hc) (by norm_num)
#print axioms phase_uniform
end PathLaw
