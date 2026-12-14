import RareCount
set_option autoImplicit false
set_option maxHeartbeats 1700000
noncomputable section
open Filter Topology Finset
namespace PathLaw
theorem telescoping {f S : ℕ→ℝ} {T : ℝ} (hp : ∀ n, 0≤S n) (hs : Tendsto S atTop atTop)
    (step : ∀ e : ℝ, 0<e → ∀ᶠ n : ℕ in atTop, ∃ m<n,
      |(f n-f m)-T*(S n-S m)|≤e*(S n-S m)) :
    Tendsto (fun n => f n/S n) atTop (𝓝 T) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨M,hM⟩ := eventually_atTop.mp (step (ε/2) (by positivity))
  let B := ∑ i ∈ range M, |f i-T*S i|
  have bound (n : ℕ) : |f n-T*S n|≤B+ε/2*S n := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases g : M≤n
      · obtain ⟨m,hm,h⟩ := hM n g
        rw [show f n-T*S n=(f m-T*S m)+((f n-f m)-T*(S n-S m)) by ring]
        refine (abs_add_le ..).trans ?_
        linarith only [ih m hm,h]
      · have h : |f n-T*S n|≤B :=
          single_le_sum (f:=fun i=>|f i-T*S i|) (fun i _=>abs_nonneg _) (mem_range.mpr (by omega))
        exact h.trans (le_add_of_nonneg_right (mul_nonneg (by positivity) (hp n)))
  filter_upwards [(hs.const_div_atTop B).eventually_lt_const (half_pos he),
      hs.eventually (eventually_gt_atTop 0)] with n v hn
  rw [Real.dist_eq,show f n/S n-T=(f n-T*S n)/S n by field_simp;ring,abs_div,abs_of_pos hn,
    div_lt_iff₀ hn]
  linarith only [bound n,(div_lt_iff₀ hn).mp v]

theorem choose_ratio {T e : ℝ} (ht : 0<T) (he : 0<e) :
    ∃ q : ℝ, 1/2≤q ∧ q<1 ∧ T-e/2≤q*T ∧ T≤q*(T+e/2) := by
  let v := min (1/2) (e/4/T)
  have p : 0<v := by unfold v;positivity
  have h : v≤1/2 := min_le_left _ _
  have g : v*T≤e/4 := (le_div_iff₀ ht).mp (min_le_right _ _)
  refine ⟨1-v,by linarith,by linarith,by linarith,?_⟩
  nlinarith

theorem round_ratio {q : ℝ} (l : 1/2≤q) (h : q<1) :
    ∀ᶠ n : ℕ in atTop, ∃ m<n, n≤2*m ∧ q*lengthR n≤lengthR m ∧
      lengthR m≤(1+q)/2*lengthR n := by
  have v : 0<1-q := by linarith
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_gt_atTop (2/(1-q)))]
    with n hn
  have a := (div_lt_iff₀ v).mp hn
  have p : 0<(n:ℝ) := (by positivity : 0<2/(1-q)).trans hn
  let m := ⌈q*(n:ℝ)⌉₊
  have lo : q*(n:ℝ)≤m := Nat.le_ceil _
  have up : (m:ℝ)<q*n+1 := Nat.ceil_lt_add_one (mul_nonneg (by linarith) p.le)
  have g : (n:ℝ)≤2*m := by nlinarith
  have s : (m:ℝ)<n := by linarith
  refine ⟨m,by exact_mod_cast s,by exact_mod_cast g,?_,?_⟩ <;> unfold lengthR <;> linarith
end PathLaw
