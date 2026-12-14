import Signs
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Ladder
noncomputable section
variable {t : ℤ} {p q : ℝ}

theorem reverse {n : ℤ} {a b : Layout} {x : ℝ} : delta n a b x= -delta n b a x := by
  unfold delta;ring
theorem pairwise (u : 2≤t) :
    let r := 4*(t:ℝ)/(1+4*t)
    let A := expected (8*t+2) (base t)
    let B := expected (8*t+2) (slide t)
    3/4<r ∧ r<1 ∧ A (1/2)<B (1/2) ∧ B (3/4)<A (3/4) ∧ A r<B r := by
  intro r A B
  have h : (2:ℝ)≤t := by exact_mod_cast u
  have pos : (0:ℝ)<1+4*t := by linarith
  have a : 3/4<r := (lt_div_iff₀ pos).mpr (by linarith)
  have b : r<1 := (div_lt_one pos).mpr (by linarith)
  have c : odds r=4*t := by
    have z : (1:ℝ)-r≠0 := by linarith
    unfold odds;rw [div_eq_iff z];unfold r;field_simp
  refine ⟨a,b,?_,?_,?_⟩
  · apply beats (by norm_num) (by norm_num)
    rw [reverse]
    have j := formula_slide u (odds (1/2))
    norm_num [odds,q_slide] at j ⊢
    nlinarith [sq_nonneg (t:ℝ)]
  · apply beats (by norm_num) (by norm_num)
    have j := formula_slide u (odds (3/4))
    norm_num [odds,q_slide] at j ⊢
    nlinarith
  · apply beats (by linarith) b
    rw [reverse,c]
    have j := formula_slide u (4*t)
    unfold q_slide at j
    have m : 0<(t:ℝ)^3 := pow_pos (by linarith) _
    nlinarith

theorem blocked (u : 4≤t) (h : 0<p) (v : p<1) (l : 2≤odds p) :
    ¬optimal (8*t+2) (base t) p := by
  have k : (4:ℝ)≤t := by exact_mod_cast u
  have m : 2≤t := by omega
  rcases le_total (odds p) 13 with r|r
  · apply reject h v (legal_slide m)
    linarith only [end_slide k l r,formula_slide m (odds p)]
  · apply reject h v (legal_outward m)
    linarith only [out_last k r,formula_outward m (odds p)]

theorem no_recovery (u : 4≤t) (h : 0<p) (l : p<q) (v : q<1)
    (d : expected (8*t+2) (slide t) p<expected (8*t+2) (base t) p) :
    ¬optimal (8*t+2) (base t) q := by
  rcases lt_or_ge (odds q) 2 with w|w
  · have m : 2≤t := by omega
    have a := l.trans v
    have k : (4:ℝ)≤t := by exact_mod_cast u
    have e : odds p<odds q := by
      unfold odds;rw [div_lt_div_iff₀ (by linarith) (by linarith)];nlinarith
    have j := sub_pos.mpr d
    rw [factor _ _ _ a] at j
    have z := pos_of_mul_pos_right j (mul_nonneg h.le (sq_nonneg _))
    have b : 0<7*(t:ℝ)^2+t+2-2*t*(odds p+odds q) := by
      nlinarith [mul_lt_mul_of_pos_left (show odds p+odds q<4 by linarith) (show (0:ℝ)<t by linarith)]
    have f := mul_pos (sub_pos.mpr e) b
    have g := formula_slide m (odds p)
    have i := formula_slide m (odds q)
    unfold q_slide at g i
    apply reject (h.trans l) v (legal_slide m)
    linarith only [g,i,f,z]
  · exact blocked u (h.trans l) v w

theorem base_never (u : 6≤t) (h : 0<p) (v : p<1) :
    ¬optimal (8*t+2) (base t) p := by
  have k : (6:ℝ)≤t := by exact_mod_cast u
  have m : 2≤t := by omega
  rcases le_total (odds p) (8/5) with r|r
  · apply reject h v (legal_inward m)
    linarith only [in_first k (odds_pos h v).le r,formula_inward m (odds p)]
  rcases le_total (odds p) 13 with b|b
  · apply reject h v (legal_slide m)
    linarith only [slide_middle k r b,formula_slide m (odds p)]
  · exact blocked (by omega) h v (by linarith)

theorem slide_never (u : 21≤t) (h : 0<p) (v : p<1) :
    ¬optimal (8*t+2) (slide t) p := by
  have k : (21:ℝ)≤t := by exact_mod_cast u
  have m : 2≤t := by omega
  have e := formula_slide m (odds p)
  rcases le_total (odds p) 2 with l|l
  · apply reject h v (legal_inward m)
    have a := formula_inward m (odds p)
    unfold delta at a e ⊢
    linarith only [b_first k (odds_pos h v).le l,e,a]
  rcases le_total (odds p) (49/4) with r|r
  · apply reject h v (legal_twice m)
    have a := formula_twice (by omega : 3≤t) (odds p)
    unfold delta at a e ⊢
    linarith only [b_middle k l r,e,a]
  · apply reject h v (legal_outward m)
    have a := formula_outward m (odds p)
    unfold delta at a e ⊢
    linarith only [b_last k r,e,a]

#print axioms pairwise
#print axioms blocked
#print axioms no_recovery
#print axioms base_never
#print axioms slide_never
end
end Ladder
