import Count21
import Seven21
set_option autoImplicit false
set_option maxHeartbeats 6000000
noncomputable section
namespace Reentry.Terminal
open Path
variable {v w : Profile} {n k : ℕ} {p q r : ℝ}

def odds (p:ℝ) := p/(1-p)

theorem odds_increase (i : p<q) (j : q<1) : odds p<odds q := by
  unfold odds
  rw [div_lt_div_iff₀ (sub_pos.mpr (i.trans j)) (sub_pos.mpr j)]
  linarith

theorem from_prob (hp : 0<p) (hq : p<q) (hr : q<r) (hu : r<1)
    (a : w.gain p≤v.gain p) (b : v.gain q<w.gain q) (c : w.gain r≤v.gain r) :
    Return v w (odds p) (odds q) (odds r) := by
  obtain ⟨i,l⟩:=invert hp (hq.trans (hr.trans hu))
  obtain ⟨j,m⟩:=invert (hp.trans hq) (hr.trans hu)
  obtain ⟨k,s⟩:=invert (hp.trans (hq.trans hr)) hu
  rw [←l,factor _ i,factor _ i] at a
  rw [←m,factor _ j,factor _ j] at b
  rw [←s,factor _ k,factor _ k] at c
  exact ⟨i,odds_increase hq (hr.trans hu),odds_increase hr hu,
    le_of_mul_le_mul_left a (by positivity),lt_of_mul_lt_mul_left b (by positivity),
    le_of_mul_le_mul_left c (by positivity)⟩

/-- Ties at the wins are allowed. Only the interior loss must be strict. -/
theorem global_return (hp : 0<p) (hq : p<q) (hr : q<r) (hu : r<1)
    (a : Best (feasible n) v p) (b : ¬Best (feasible n) v q) (c : Best (feasible n) v r) :
    8*(odds p)^2 < (n:ℝ)*↑(n-1)*↑(2*n-1) ∧
    (∀ k:ℕ, (k:ℝ)<odds p → 8*(k^2+3*k+1)≤n*(n-1)*(2*n-1)) ∧
    (∀ k:ℕ, (k:ℝ)<odds p → (k+2)*(k+3)+2 ≤ 3*capacity n) := by
  have u : ¬∀ w, feasible n w → w.gain q≤v.gain q := fun l=>b ⟨a.1,l⟩
  push_neg at u
  obtain ⟨w,g,m⟩:=u
  have t:=from_prob hp hq hr hu (a.2 w g) m (c.2 w g)
  exact ⟨terminal_bound a.1 t,fun _ h=>discrete_bound a.1 t h,
    fun _ h=>strict_cap (path_table a.1) (path_table g) t h⟩

theorem one_step (hn : 4≤n) (h : Neighbors v w n)
    (hp : 0<p) (hq : p<q) (hr : q<r) (hu : r<1)
    (a : w.gain p≤v.gain p) (b : v.gain q<w.gain q) (c : w.gain r≤v.gain r) :
    (↑(n/2):ℝ)*p+1 ≤ ↑(n/2) := by
  have f:=move_ceiling h hn (from_prob hp hq hr hu a b c)
  unfold odds at f
  have g:= (div_le_iff₀ (sub_pos.mpr (hq.trans (hr.trans hu)))).mp
    (show p/(1-p)≤(↑(n/2):ℝ)-1 by linarith only [f])
  linarith only [g]

theorem step_width (h : Neighbors v w n)
    (hp : 0<p) (ht : 1≤2*p) (hq : p<q) (hr : q<r) (hu : r<1)
    (a : w.gain p≤v.gain p) (b : v.gain q<w.gain q) (c : w.gain r≤v.gain r) :
    1≤(↑(n-1):ℝ)^2*(r-p) := by
  have ret:=from_prob hp hq hr hu a b c
  have hx : 1≤odds p := by
    unfold odds
    rw [le_div_iff₀ (sub_pos.mpr (hq.trans (hr.trans hu)))]
    linarith only [ht]
  obtain ⟨f,_,d⟩:=(convex_gap ret).2 1 hx
  unfold gap at f
  have cap : 4*(A v w:ℝ) ≤ (↑(n-1):ℝ)^2 := by exact_mod_cast move_bound h
  have ee : (A v w:ℝ)+B v w+C v w ≤ (↑(n-1):ℝ)^2 := by linarith only [f,d,cap]
  rw [Profile.normalize,Profile.normalize] at a b c
  have i : (w.poly.gap v.poly).val p ≤ 0 := by
    rw [Quad.val_gap];exact sub_nonpos.mpr (le_of_mul_le_mul_left a hp)
  have j : 0 < (w.poly.gap v.poly).val q := by
    rw [Quad.val_gap];exact sub_pos.mpr (lt_of_mul_lt_mul_left b (hp.trans hq).le)
  have k : (w.poly.gap v.poly).val r ≤ 0 := by
    rw [Quad.val_gap];exact sub_nonpos.mpr (le_of_mul_le_mul_left c (hp.trans (hq.trans hr)))
  apply le_trans (Quad.excursion hq hr i j k)
  apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr (hq.trans hr).le)
  simp only [Quad.gap,Int.cast_sub,Profile.coeff]
  simp only [A,B,C,Int.cast_sub,Int.cast_natCast] at ee
  linarith only [ee]

#print axioms step_width

theorem late_changes {m : ℕ} {W : ℕ→Profile} {P : ℕ→ℝ}
    (hn : 4≤n) (s : Changes (feasible n) W P m)
    (b : (Real.sqrt n)^3/2≤odds (P 0)) :
    (m:ℝ)≤3*(Real.sqrt n)^5 := by
  have high (i:ℕ) (a:i≤m) : (Real.sqrt n)^3/2≤odds (P i) := by
    induction i with
    | zero=>exact b
    | succ i ih=>exact (ih (by omega)).trans (odds_increase (s.diff i a).1 (s.inside _ a).2).le
  apply high_switches (w:=W) (x:=fun i=>odds (P i)) hn
  refine ⟨high,fun i a=>(s.lead i a).1,?_,?_⟩
  · intro i a v f l
    have h:=(s.lead i a).2 v f l.symm
    obtain ⟨t,k⟩:=invert (s.inside i a).1 (s.inside i a).2
    rw [← k,factor _ t,factor _ t] at h
    exact lt_of_mul_lt_mul_left h (by positivity)
  · intro i a
    exact ⟨odds_increase (s.diff i a).1 (s.inside (i+1) a).2,(s.diff i a).2⟩

/-- Allowing an isolated final tie at probability one would invalidate the exclusion. -/
theorem endpoint_exception (k:ℕ) (h:0<k) :
    ∃ v w, Table (k+1) v ∧ Table (k+1) w ∧
    w.gain (prob k)=v.gain (prob k) ∧
    v.gain (prob ((k:ℝ)+1))<w.gain (prob ((k:ℝ)+1)) ∧ v.gain 1=w.gain 1 := by
  let v:Profile:=⟨k,2*k,k+1⟩
  let w:Profile:=⟨0,2*k+1,k+1⟩
  have l : 0<(k:ℝ) := by exact_mod_cast h
  have d : 0<(k:ℝ)+1 := by positivity
  refine ⟨v,w,⟨k,0,0,k,k,0,?_⟩,⟨0,0,0,k,k,1,?_⟩,?_,?_,?_⟩
  · dsimp [v];omega
  · dsimp [w];omega
  · rw [factor _ l,factor _ l]
    simp only [score,v,w]
    push_cast
    ring
  · rw [factor _ d,factor _ d]
    apply mul_lt_mul_of_pos_left _ (by positivity)
    simp only [score,v,w]
    push_cast
    linarith
  · simp [Profile.gain,v,w]

#print axioms global_return
#print axioms one_step
#print axioms late_changes
#print axioms boundary
#print axioms last_integer
#print axioms endpoint_exception
end Reentry.Terminal

namespace Reentry.Tail.Small
open Terminal

theorem family (L:ℕ) :
    Return (leftPlan L) (movedPlan L) (2*(L:ℝ)+2) (2*(L:ℝ)+4) (2*(L:ℝ)+6) ∧
    (order L:ℝ)≤8*(2*(L:ℝ)+2) ∧
    (order L:ℝ)^2*(prob (2*(L:ℝ)+6)-prob (2*(L:ℝ)+2))≤49 := by
  refine ⟨⟨by positivity,by linarith,by linarith,?_,?_,?_⟩,?_,?_⟩
  · rw [← sub_nonneg,←diff,parabola];linarith
  · rw [← sub_neg,←diff,parabola];linarith
  · rw [← sub_nonneg,←diff,parabola];linarith
  · rw [total_order]
    push_cast
    linarith [Nat.cast_nonneg (α:=ℝ) L]
  · have ident : prob (2*(L:ℝ)+6)-prob (2*(L:ℝ)+2) =
        4/((2*(L:ℝ)+3)*(2*(L:ℝ)+7)) := by
      unfold prob
      field_simp
      ring
    rw [total_order,ident,←mul_div_assoc,div_le_iff₀ (by positivity)]
    push_cast
    nlinarith [Nat.cast_nonneg (α:=ℝ) L]

#print axioms family
end Reentry.Tail.Small
