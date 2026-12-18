import Holomorphic29
set_option autoImplicit false
set_option maxHeartbeats 8000000
namespace LimitPath
noncomputable section
open Filter Topology

variable {p : ℂ}

def partial29 (k : ℕ) (p : ℂ) : C4 :=
  ∑ n ∈ Finset.range k, p^n • diskSeries29.coeff n

theorem term_bound29 (p : ℂ) (n : ℕ) :
    ‖p^n • diskSeries29.coeff n‖ ≤ 4*((2000/251)*‖p‖)^n := by
  rw [norm_smul,norm_pow]
  apply (mul_le_mul_of_nonneg_left (coeff_bound29 n) (pow_nonneg (norm_nonneg _) n)).trans
  rw [mul_pow]
  exact le_of_eq (by ring)

theorem absolute29 (h : ‖p‖ < 251/2000) :
    Summable (fun n : ℕ => ‖p^n • diskSeries29.coeff n‖) := by
  have b:= (summable_geometric_of_lt_one (show 0≤(2000/251)*‖p‖ by positivity) (by linarith)).mul_left 4
  exact b.of_nonneg_of_le (fun _=>norm_nonneg _) (term_bound29 p)

theorem truncation29 (h : ‖p‖ < 251/2000) (k : ℕ) :
    ‖branch29 p-partial29 k p‖ ≤ 4*((2000/251)*‖p‖)^k / (1-(2000/251)*‖p‖) := by
  let f : ℕ→C4 := fun n => p^n • diskSeries29.coeff n
  have a : HasSum f (branch29 p) := series29 h
  have b : branch29 p-partial29 k p = ∑' n, f (n+k) := by
    rw [←a.tsum_eq,←a.summable.sum_add_tsum_nat_add k]
    exact add_sub_cancel_left _ _
  rw [b]
  have t : Summable (fun n : ℕ => ‖f (n+k)‖) :=
    (summable_nat_add_iff k).mpr (absolute29 h)
  let r := (2000/251)*‖p‖
  have u : 0≤r := by unfold r; positivity
  have v : r<1 := by unfold r; linarith
  have z := (hasSum_geometric_of_lt_one u v).mul_left (4*r^k)
  have dom (n : ℕ) : ‖f (n+k)‖ ≤ 4*r^k*r^n := by
    apply (term_bound29 p (n+k)).trans
    rw [pow_add]
    unfold r
    exact le_of_eq (by ring)
  apply (norm_tsum_le_tsum_norm t).trans
  apply (t.tsum_le_tsum dom z.summable).trans
  rw [z.tsum_eq,div_eq_mul_inv]
#print axioms absolute29
#print axioms truncation29
end
end LimitPath
