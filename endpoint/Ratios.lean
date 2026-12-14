import Alternation
set_option autoImplicit false
set_option maxHeartbeats 3500000
noncomputable section
namespace Ends
open PathLaw Shortcuts Shortcuts.Spectrum Filter Topology
variable {n h : ℕ} {t : ℝ} {f : Frame n t} {j : Row} {z w : ℤ}

variable {m J : ℕ} {x y : ℤ}


private def recLaw (f : ℕ → ℕ) := ∀ k, f (k+2)+f k+8=6*f (k+1)
private def errSeq (f g : ℕ → ℕ) (r : ℝ) (k : ℕ) := ((g k:ℝ)-2)-r*((f k:ℝ)-2)

private theorem ratio_of_rec {a b : ℕ → ℕ} {r : ℝ}
    (p : StrictMono a) (u : recLaw a) (v : recLaw b)
    (s : errSeq a b r 1=(3-2*R)*errSeq a b r 0) :
    Tendsto (fun k => (b k:ℝ)/a k) atTop (𝓝 r) := by
  have recR (f : ℕ → ℕ) (h : recLaw f) (k : ℕ) :
      (f (k+2):ℝ)+f k+8=6*(f (k+1):ℝ) := by exact_mod_cast h k
  let E := errSeq a b r
  have step (k : ℕ) : E (k+1)=(3-2*R)*E k := by
    induction k with
    | zero => exact s
    | succ k ih =>
      have t : E (k+2)+E k=6*E (k+1) := by
        unfold E errSeq
        linear_combination recR b v k - r*recR a u k
      change E (k+2)=_ * E (k+1)
      linear_combination t + (3+2*R)*ih - 4*E k*rsq
  have bd (k : ℕ) : |E k|≤|E 0| := by
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      rw [step,abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (by rw [abs_le];constructor <;> linarith [rb.1,rb.2])).trans ih
  rw [Metric.tendsto_nhds]
  intro ε he
  obtain ⟨q,hq⟩ := exists_nat_gt ((|E 0|+|2-2*r|)/ε)
  filter_upwards [eventually_ge_atTop (q+1)] with k hk
  have x : k≤a k := p.id_le k
  have ap : 0<(a k:ℝ) := by exact_mod_cast (show 0<a k by omega)
  have g := (div_lt_iff₀ he).mp (hq.trans_le (show (q:ℝ)≤a k by exact_mod_cast (show q≤a k by omega)))
  rw [Real.dist_eq,show (b k:ℝ)/a k-r=((b k:ℝ)-r*a k)/a k by field_simp;ring,abs_div,abs_of_pos ap,div_lt_iff₀ ap]
  rw [show (b k:ℝ)-r*a k=E k+(2-2*r) by unfold E errSeq;ring]
  exact (abs_add_le _ _).trans_lt (by linarith only [g,bd k])

def firstRatio := (9+4*R)/7
def secondRatio := (11+6*R)/7

theorem two_ratios :
    Tendsto (fun k => (rightSeed.sz k:ℝ)/leftSeed.sz k) atTop (𝓝 firstRatio) ∧
    Tendsto (fun k => (leftSeed.sz (k+1):ℝ)/rightSeed.sz k) atTop (𝓝 secondRatio) ∧
    firstRatio<secondRatio ∧ firstRatio*secondRatio=base := by
  have l : recLaw leftSeed.sz := recurrence _ leftOK rfl
  have r : recLaw rightSeed.sz := recurrence _ rightOK rfl
  have m : recLaw (fun k => leftSeed.sz (k+1)) := fun k => l (k+1)
  obtain ⟨a,b,c,d⟩ := starts
  refine ⟨ratio_of_rec (Ticket.sz_mono leftOK) l r ?_,ratio_of_rec (Ticket.sz_mono rightOK) r m ?_,?_,?_⟩
  · unfold errSeq firstRatio;rw [a,b,c,d];push_cast; nlinarith [rsq]
  · unfold errSeq secondRatio
    simp only [show 1+1=2 by rfl,show 0+1=1 by rfl,show leftSeed.sz 2=311 by decide,b,c,d]
    push_cast;nlinarith [rsq]
  · unfold firstRatio secondRatio;linarith [rb.1]
  · unfold firstRatio secondRatio base;nlinarith [rsq]

#print axioms two_ratios
end Ends
