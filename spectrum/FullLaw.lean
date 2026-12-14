import RareAll
set_option autoImplicit false
set_option maxHeartbeats 2100000
open Finset Filter Topology
noncomputable section
namespace PathLaw

def empirical (p : ℕ→ℝ) (y : ℝ) (N : ℕ) :=
  (#((Icc 1 N).filter fun i : ℕ => (i:ℝ)*p i<y):ℝ)/N

private theorem pairs (p : ℕ→ℝ) (y : ℝ) (n : ℕ) :
    paired (scaled p false) (scaled p true) y n =
      (∑ i∈range (2*n),ind ((i:ℝ)*p i<y))/lengthR n := by
  have eq : (∑ i ∈ range n, ind (scaled p false i<y))+
      (∑ i ∈ range n, ind (scaled p true i<y))=∑ i∈range (2*n),ind ((i:ℝ)*p i<y) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ,sum_range_succ,show 2*(n+1)=2*n+1+1 by omega,sum_range_succ _ (2*n+1),
        sum_range_succ _ (2*n),←ih]
      simp only [scaled,size,show false.toNat=0 by rfl,show true.toNat=1 by rfl,Nat.add_zero]
      ring
  unfold paired frequency rate lengthR
  rw [←eq,←add_div]
  ring

private theorem empirical_gap (p : ℕ→ℝ) (y : ℝ) {n : ℕ} (h : 0<n) :
    |empirical p y n-(∑ i∈range (2*(n/2)),ind ((i:ℝ)*p i<y))/(n:ℝ)|≤3/(n:ℝ) := by
  let f (i : ℕ) := ind ((i:ℝ)*p i<y)
  have a (i : ℕ) : 0≤f i ∧ f i≤1 := by unfold f ind;split <;> norm_num
  have eq : empirical p y n=((∑ i∈range (n+1),f i)-f 0)/n := by
    rw [←show (∑ i ∈ range 1, f i)=f 0 by simp,←sum_Ico_eq_sub f (by omega : 1≤n+1),
      Nat.Ico_succ_right]
    unfold empirical f ind;rw [sum_boole]
  rw [eq,←sub_div,abs_div,abs_of_pos (by positivity : 0<(n:ℝ))]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have l : 2*(n/2)≤n+1 := by omega
  have r : 0≤∑ i∈Ico (2*(n/2)) (n+1),f i := sum_nonneg (fun i _=>(a i).1)
  have s : (∑ i∈Ico (2*(n/2)) (n+1),f i)≤2 := by
    apply (sum_le_sum (g:=fun _=>1) (fun i _=>(a i).2)).trans
    rw [sum_const,Nat.card_Ico,nsmul_eq_mul,mul_one]
    exact_mod_cast (show n+1-2*(n/2)≤2 by omega)
  rw [sum_Ico_eq_sub f l] at r s
  change |(∑ i ∈ range (n+1),f i)-f 0-(∑ i∈range (2*(n/2)),f i)|≤3
  rw [abs_le];constructor <;> linarith [(a 0).1,(a 0).2]

theorem path_law (p : ℕ→ℝ) (hp : ∀ n, Shortcuts.sizeCut≤n → Shortcuts.Spectrum.Threshold n (p n))
    {y : ℝ} (hy : y≠atom) :
    Tendsto (empirical p y) atTop (𝓝 (cdf y)) := by
  have h : Tendsto (fun n : ℕ => n/2) atTop atTop := by
    apply tendsto_atTop.mpr
    intro k
    filter_upwards [eventually_ge_atTop (2*k)] with n hn
    omega
  have z := (tendsto_natCast_atTop_atTop (R:=ℝ)).const_div_atTop 3
  have v := (mixture (graph_tracks hp false) (graph_tracks hp true) hy).comp h
  have g := v.mul half_limit
  rw [mul_one] at g
  have j : Tendsto (fun n : ℕ=> (∑ i∈range (2*(n/2)),ind ((i:ℝ)*p i<y))/(n:ℝ))
      atTop (𝓝 (cdf y)) := by
    apply g.congr'
    filter_upwards [eventually_ge_atTop 2] with n hn
    have k : 0<n/2 := by omega
    have q : 0<lengthR (n/2) := by unfold lengthR;positivity
    change paired (scaled p false) (scaled p true) y (n/2)*(lengthR (n/2)/(n:ℝ))=_
    rw [pairs,←mul_div_assoc,div_mul_cancel₀ _ q.ne']
  have lo := j.sub z;have hi := j.add z
  rw [sub_zero] at lo;rw [add_zero] at hi
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lo hi
  · filter_upwards [eventually_gt_atTop 0] with n hn
    linarith only [(abs_le.mp (empirical_gap p y hn)).1]
  · filter_upwards [eventually_gt_atTop 0] with n hn
    linarith only [(abs_le.mp (empirical_gap p y hn)).2]

#print axioms path_law
end PathLaw
