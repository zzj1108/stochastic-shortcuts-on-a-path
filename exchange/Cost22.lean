import Bridge22
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 7000
noncomputable section
namespace Reentry.Exchange
open Path Shortcuts Finset
variable {n : ℕ}

variable {p : ℝ} {e a b : Chord n} {s : ℕ}

def mean (e a b : Chord n) (p : ℝ) := avg (iid a b p) (excess e)

theorem strict_floor (h : Optimal e a b p) (hp:0<p) (hu:p≤1) (hn:7≤n) :
    (n:ℝ)-9<98*mean e a b p :=
  refined_floor (iid_law a b hp hu) (best_reply h hp) (by simp) hn

theorem span_cost (ok : admissible e) (fs : Net n) : excess e fs≤↑(span e-1) := by
  unfold excess
  exact_mod_cast Nat.sub_le_sub_right (span_bound ok fs) 1

theorem full_cost (h : Optimal e a b p) (hp:0<p) (hu:p≤1) :
    mean e a b p ≤ (1-p^2)*(↑(span e-1):ℝ)+p^2*excess e [a,b] := by
  have u : 0≤p*(1-p):=mul_nonneg hp.le (by linarith)
  have g := mul_le_mul_of_nonneg_left (span_cost h.1.1 []) (sq_nonneg (1-p))
  have j := mul_le_mul_of_nonneg_left (span_cost h.1.1 [a]) u
  have k := mul_le_mul_of_nonneg_left (span_cost h.1.1 [b]) u
  simp only [mean,iid,avg]
  linarith only [g,j,k]

theorem single_cost (h : Optimal e a b p) (hp:0<p) (hu:p≤1) :
    mean e a b p ≤ (1-p)*(↑(span e-1):ℝ)+p*excess e [a] := by
  have u : 0≤p*(1-p):=mul_nonneg hp.le (by linarith)
  have g := mul_le_mul_of_nonneg_left (span_cost h.1.1 []) (sq_nonneg (1-p))
  have k := mul_le_mul_of_nonneg_left (span_cost h.1.1 [b]) u
  have r : residual e [a,b]≤residual e [a] := less_dist (by simp) _ _
  have w : excess e [a,b]≤excess e [a] := by
    unfold excess;exact_mod_cast Nat.sub_le_sub_right r 1
  simp only [mean,iid,avg]
  linarith only [g,k,mul_le_mul_of_nonneg_left w (sq_nonneg p)]

theorem high_cycle (h : Optimal e a b p) (hp:0<p) (hu:p≤1) (hn:7≤n) :
    (n:ℝ)-9 < 98*((1-p^2)*(↑(span e-1):ℝ)+p^2*excess e [a,b]) ∧
    (n:ℝ)-9 < 98*((1-p)*(↑(span e-1):ℝ)+p*excess e [a]) := by
  have l:=strict_floor h hp hu hn
  exact ⟨by linarith only [l,full_cost h hp hu],by linarith only [l,single_cost h hp hu]⟩

theorem long (h : Optimal e a b p) (hp:0<p) (hu:p≤1) (hn:7≤n) :
    n+89<98*span e := by
  have t := span_cost h.1.1 [a]
  have l := (high_cycle h hp hu hn).2
  have r : (n:ℝ)-9<98*(↑(span e-1):ℝ) := by
    linarith only [l,mul_le_mul_of_nonneg_left t hp.le]
  have d : (n:ℝ)<98*(↑(span e-1):ℝ)+9 := by linarith
  have z : n<98*(span e-1)+9:=by exact_mod_cast d
  have u:=(admissible_span e).mp h.1.1
  omega

#print axioms strict_floor
#print axioms high_cycle
#print axioms long
end Reentry.Exchange

