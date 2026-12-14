import RareSum
import RarePowers
set_option autoImplicit false
set_option maxHeartbeats 2100000
noncomputable section
open Filter Topology Finset
namespace PathLaw
private theorem squeeze_delta {q e T D B v w f : ℝ}
    (p : 0<q) (pt : 0<T) (hd : 0≤D)
    (l : T-e/2≤q*T) (u : T≤q*(T+e/2))
    (a : q*D≤v) (b : q*w≤D)
    (x : T*v-B≤f) (z : f≤T*w+B) (y : B≤e/2*D) : |f-T*D|≤e*D := by
  have s := mul_le_mul_of_nonneg_right l hd
  have r := mul_le_mul_of_nonneg_right u hd
  have h := mul_le_mul_of_nonneg_left a pt.le
  have j := mul_le_mul_of_nonneg_left b pt.le
  have k : T*w≤(T+e/2)*D := by
    apply le_of_mul_le_mul_left _ p
    linarith only [j,r]
  rw [abs_le];constructor <;> linarith only [s,h,x,z,y,k]

theorem length_tendsto : Tendsto lengthR atTop atTop := by
  apply tendsto_atTop_mono _ (tendsto_natCast_atTop_atTop (R:=ℝ))
  intro n;unfold lengthR;linarith [Nat.cast_nonneg (α:=ℝ) n]

theorem sparse_pairs {b c : ℝ} (hb : 0<b) (hd : b<1) (hc : 0<c) :
    Tendsto (fun n : ℕ => countPairs b c n/(lengthR n)^(1-b))
      atTop (𝓝 (c/(tailConstant*(1-b)))) := by
  let T := c/(tailConstant*(1-b))
  have dp : 0<1-b := sub_pos.mpr hd
  have kp : 0<tailConstant := by unfold tailConstant;linarith [rb.1]
  have tp : 0<T := by unfold T;positivity
  have rp : 0<R := by linarith [rb.1]
  have sl := (tendsto_rpow_atTop dp).comp length_tendsto
  apply telescoping (f:=countPairs b c) (S:=fun i=>lengthR i^(1-b)) (T:=T)
    (fun i=>by unfold lengthR;positivity) sl
  intro e he
  obtain ⟨q,l,h,p,u⟩ := choose_ratio tp he
  have qp : 0<q := by linarith
  have γ : 0<e/2*(q*(1-b)*((1-q)/2)) := by have hh := sub_pos.mpr h;positivity
  have sm := ((tendsto_rpow_atTop hb).comp (tendsto_natCast_atTop_atTop (R:=ℝ))).const_div_atTop c
  filter_upwards [round_ratio l h,block_decay dp γ,sm.eventually_lt_const rp,
    eventually_ge_atTop cutoff,(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
      (eventually_ge_atTop (101*error))] with n sizeBound smallBill small big large
  obtain ⟨m,mn,half,q1,q2⟩ := sizeBound
  have np : 0<n := Nat.lt_of_lt_of_le (by decide : 0<cutoff) big
  have mp : 0<m := by omega
  have yp : 0<lengthR m := by unfold lengthR;positivity
  have rel : lengthR m≤lengthR n := by unfold lengthR;gcongr
  have yp' : 0<(n:ℝ) := by positivity
  have sn : c/(lengthR m)^b≤R := by
    have t : (n:ℝ)≤lengthR m := by unfold lengthR;exact_mod_cast half
    exact (div_le_div_of_nonneg_left hc.le (by positivity)
      (Real.rpow_le_rpow yp'.le t hb.le)).trans (le_of_lt small)
  have w := count_bounds mn.le half Nat.lt_log2_self.le big large hb hc sn
  have eq (v : ℝ) (pv : 0<v) :
      2*((n:ℝ)-m)*(c/v^b/tailConstant)=T*((1-b)*((lengthR n-lengthR m)/v^b)) := by
    unfold T lengthR
    field_simp
    ring
  dsimp only at w
  rw [eq _ (yp.trans_le rel),eq _ yp] at w
  have g := power_block yp rel hb hd qp q1
  have growth := block_growth yp rel hb hd qp q1 q2
  refine ⟨m,mn,?_⟩
  apply squeeze_delta qp tp (sub_nonneg.mpr (Real.rpow_le_rpow yp.le rel dp.le))
    p u g.1 g.2 w.1 w.2
  change 2*blockErr (n.log2+1) ≤ e/2*(q*(1-b)*((1-q)/2))*(lengthR n)^(1-b) at smallBill
  linarith only [mul_le_mul_of_nonneg_left growth (half_pos he).le,smallBill]
#print axioms sparse_pairs
end PathLaw
