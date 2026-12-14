import RareLimit
set_option autoImplicit false
set_option maxHeartbeats 1800000
open Finset Filter Topology
noncomputable section
namespace PathLaw

theorem pair_eq (b c : ℝ) (n : ℕ) :
    countPairs b c n=∑ i∈range (2*n), rare b c i := by
  induction n with
  | zero => simp [countPairs]
  | succ n ih =>
    unfold countPairs at ih ⊢
    rw [sum_range_succ,ih,show 2*(n+1)=2*n+1+1 by omega,sum_range_succ,sum_range_succ]
    simp [size,add_assoc]

def tally (p : ℕ→ℝ) (α c : ℝ) (N : ℕ) :=
  #((Icc 1 N).filter fun i : ℕ => (i:ℝ)^α*p i≤c)
def band (p : ℕ→ℝ) (α a c : ℝ) (N : ℕ) :=
  #((Icc 1 N).filter fun i : ℕ => a<(i:ℝ)^α*p i ∧ (i:ℝ)^α*p i≤c)

theorem truncate (p : ℕ→ℝ) (hp : ∀ n, Shortcuts.sizeCut≤n → Shortcuts.Spectrum.Threshold n (p n))
    (b c : ℝ) (n : ℕ) :
    |(tally p (1+b) c n:ℝ)-countPairs b c (n/2)|≤(Shortcuts.sizeCut:ℝ)+3 := by
  let f (i : ℕ) := ind ((i:ℝ)^(1+b)*p i≤c)
  have eq : (tally p (1+b) c n:ℝ)=(∑ i∈range (n+1),f i)-f 0 := by
    rw [←show (∑ i ∈ range 1, f i)=f 0 by simp,←sum_Ico_eq_sub f (by omega : 1≤n+1),
      Nat.Ico_succ_right]
    unfold tally f ind
    rw [sum_boole]
  have diff : |(∑ i∈range (n+1), f i)-(∑ i∈range (n+1),rare b c i)|≤(Shortcuts.sizeCut:ℝ) := by
    rw [←sum_sub_distrib]
    refine (abs_sum_le_sum_abs ..).trans ?_
    let T := fun i : ℕ => if i<Shortcuts.sizeCut then (1:ℝ) else 0
    have d (i : ℕ) : |f i-rare b c i|≤T i := by
      by_cases h : i<Shortcuts.sizeCut
      · unfold T f rare ind;rw [if_pos h];split_ifs <;> norm_num
      · have u := Shortcuts.Spectrum.threshold_unique (hp i (le_of_not_gt h)) (correct i (le_of_not_gt h))
        unfold T f rare ind;rw [if_neg h,u,sub_self,abs_zero]
    refine (sum_le_sum (fun i _=>d i)).trans ?_
    unfold T
    rw [sum_boole]
    have z : ((range (n+1)).filter (fun i=>i<Shortcuts.sizeCut))⊆range Shortcuts.sizeCut :=
      fun i hi=>mem_range.mpr (mem_filter.mp hi).2
    exact_mod_cast (card_le_card z).trans_eq (card_range _)
  have rem : 0≤(∑ i∈range (n+1),rare b c i)-∑ i∈range (2*(n/2)),rare b c i ∧
      (∑ i∈range (n+1),rare b c i)-(∑ i∈range (2*(n/2)),rare b c i)≤2 := by
    have l : 2*(n/2)≤n+1 := by omega
    rw [←sum_Ico_eq_sub _ l]
    refine ⟨sum_nonneg (fun i _=>(rare_range ..).1),?_⟩
    apply (sum_le_sum (g:=fun _=>1) (fun i _=>(rare_range ..).2)).trans
    rw [sum_const,Nat.card_Ico,nsmul_eq_mul,mul_one]
    exact_mod_cast (show n+1-2*(n/2)≤2 by omega)
  have a : 0≤f 0 ∧ f 0≤1 := by unfold f ind;split <;> norm_num
  rw [eq,pair_eq,abs_le]
  rw [abs_le] at diff
  constructor <;> linarith

theorem half_limit : Tendsto (fun n : ℕ=> lengthR (n/2)/(n:ℝ)) atTop (𝓝 1) := by
  have h := tendsto_natCast_atTop_atTop (R:=ℝ)
  have g := (tendsto_const_nhds (x:=(1:ℝ))).sub (h.const_div_atTop 1)
  rw [sub_zero] at g
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' g tendsto_const_nhds
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have a : (n:ℝ)≤lengthR (n/2)+1 := by unfold lengthR;exact_mod_cast (show n≤2*(n/2)+1 by omega)
    have p : 0<(n:ℝ) := by positivity
    change 1-1/(n:ℝ)≤_
    rw [sub_le_iff_le_add,←add_div,le_div_iff₀ p,one_mul];exact a
  · filter_upwards [eventually_gt_atTop 0] with n hn
    rw [div_le_iff₀ (by positivity : 0<(n:ℝ)),one_mul]
    unfold lengthR;exact_mod_cast (show 2*(n/2)≤n by omega)

theorem sparse_all (p : ℕ→ℝ) (hp : ∀ n, Shortcuts.sizeCut≤n → Shortcuts.Spectrum.Threshold n (p n))
    {b c : ℝ} (hb : 0<b) (hd : b<1) (hc : 0<c) :
    Tendsto (fun n : ℕ => (tally p (1+b) c n:ℝ)/(n:ℝ)^(1-b))
      atTop (𝓝 (c/(tailConstant*(1-b)))) := by
  have dp := sub_pos.mpr hd
  have h : Tendsto (fun n : ℕ => n/2) atTop atTop := by
    apply tendsto_atTop.mpr
    intro k
    filter_upwards [eventually_ge_atTop (2*k)] with n hn
    omega
  have v := (sparse_pairs hb hd hc).comp h
  have g := v.mul (half_limit.rpow_const (p:=1-b) (Or.inr dp.le))
  rw [Real.one_rpow,mul_one] at g
  have j : Tendsto (fun n : ℕ=> countPairs b c (n/2)/(n:ℝ)^(1-b))
      atTop (𝓝 (c/(tailConstant*(1-b)))) := by
    apply g.congr'
    filter_upwards [eventually_ge_atTop 2] with n hn
    have k : 0<n/2 := by omega
    have q : 0<lengthR (n/2) := by unfold lengthR;positivity
    change countPairs b c (n/2)/(lengthR (n/2))^(1-b)*(lengthR (n/2)/(n:ℝ))^(1-b)=_
    rw [Real.div_rpow q.le (by positivity)]
    have qt : (lengthR (n/2))^(1-b)≠0 := by positivity
    rw [←mul_div_assoc,div_mul_cancel₀ _ qt]
  have z := ((tendsto_rpow_atTop dp).comp (tendsto_natCast_atTop_atTop (R:=ℝ))).const_div_atTop
    ((Shortcuts.sizeCut:ℝ)+3)
  have lo := j.sub z;have hi := j.add z
  rw [sub_zero] at lo;rw [add_zero] at hi
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lo hi
  · refine Eventually.of_forall fun n=>?_
    change countPairs b c (n/2)/(n:ℝ)^(1-b)-((Shortcuts.sizeCut:ℝ)+3)/(n:ℝ)^(1-b)≤_
    rw [←sub_div]
    exact div_le_div_of_nonneg_right (by linarith only [(abs_le.mp (truncate p hp b c n)).1]) (by positivity)
  · refine Eventually.of_forall fun n=>?_
    change _≤countPairs b c (n/2)/(n:ℝ)^(1-b)+((Shortcuts.sizeCut:ℝ)+3)/(n:ℝ)^(1-b)
    rw [←add_div]
    exact div_le_div_of_nonneg_right (by linarith only [(abs_le.mp (truncate p hp b c n)).2]) (by positivity)

theorem shrinking_targets (p : ℕ→ℝ) (hp : ∀ n, Shortcuts.sizeCut≤n → Shortcuts.Spectrum.Threshold n (p n))
    {α c : ℝ} (ha : 1<α) (hb : α<2) (hc : 0<c) :
    Tendsto (fun n : ℕ => (tally p α c n:ℝ)/(n:ℝ)^(2-α))
      atTop (𝓝 (c/((10+7*Real.sqrt 2)*(2-α)))) := by
  have h := sparse_all p hp (b:=α-1) (by linarith) (by linarith) hc
  rw [show 1+(α-1)=α by ring,show 1-(α-1)=2-α by ring] at h
  exact h

theorem shrinking_band (p : ℕ→ℝ) (hp : ∀ n, Shortcuts.sizeCut≤n → Shortcuts.Spectrum.Threshold n (p n))
    {α a c : ℝ} (ha : 1<α) (hb : α<2) (h0 : 0<a) (hc : a<c) :
    Tendsto (fun n : ℕ => (band p α a c n:ℝ)/(n:ℝ)^(2-α))
      atTop (𝓝 ((c-a)/((10+7*Real.sqrt 2)*(2-α)))) := by
  have h := (shrinking_targets p hp ha hb (h0.trans hc)).sub (shrinking_targets p hp ha hb h0)
  rw [←sub_div] at h
  apply h.congr'
  refine Eventually.of_forall fun n=>?_
  dsimp only
  rw [←sub_div]
  congr 1
  unfold tally band
  rw [←sum_boole,←sum_boole,←sum_boole,←sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  dsimp only
  by_cases l : (i:ℝ)^α*p i≤a
  · simp [l,l.trans hc.le,not_lt.mpr l]
  · simp [l,lt_of_not_ge l]
#print axioms shrinking_targets
#print axioms shrinking_band
end PathLaw
