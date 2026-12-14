import TripleGraph
import ScaleAnalysis
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section
namespace Triple
open Shortcuts

def gain (s : Data) (p : ℝ) :=
  p*(1-p)^2*s.S+p^2*(1-p)*s.T+p^3*s.U

theorem by_states (s : Data) (p : ℝ) (a b c d e f : ℕ) (u : a+b+c=s.S) (v : d+e+f=s.T) :
    p*(1-p)^2*a+p*(1-p)^2*b+p*(1-p)^2*c+
    p^2*(1-p)*d+p^2*(1-p)*e+p^2*(1-p)*f+p^3*s.U=gain s p := by
  rw [gain,←u,←v];push_cast;ring

theorem savings (s t : Data) (d : dominates s t=true) {p : ℝ} (h : 0≤p) (l : p≤1) :
    gain t p≤gain s p := by
  simp only [dominates,Bool.and_eq_true,decide_eq_true_eq] at d
  have a : 0≤1-p := by linarith
  unfold gain
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left (by exact_mod_cast d.1.1) (by positivity))
    (mul_le_mul_of_nonneg_left (by exact_mod_cast d.1.2) (by positivity)))
    (mul_le_mul_of_nonneg_left (by exact_mod_cast d.2) (by positivity))

def start := 1-Real.sqrt 2/2
def finish := (5-Real.sqrt 13)/2
def winner (p : ℝ) := if p≤start then A else if p≤finish then B else C

theorem order : 0<start ∧ start<finish ∧ finish<1 := by
  have a := Real.sq_sqrt (show (0:ℝ)≤2 by norm_num)
  have b := Real.sq_sqrt (show (0:ℝ)≤13 by norm_num)
  have r := Real.sqrt_nonneg 2;have s := Real.sqrt_nonneg 13
  have h₁ : 1<Real.sqrt 2 := by nlinarith
  have h₂ : Real.sqrt 13<4 := by nlinarith
  unfold start finish; refine ⟨?_,?_,?_⟩ <;> nlinarith

theorem crossing {p : ℝ} (h : 0<p) (l : p≤1) :
    (gain B p≤gain A p ↔ p≤start) ∧ (gain A p≤gain B p ↔ start≤p) ∧
    (gain C p≤gain B p ↔ p≤finish) ∧ (gain B p≤gain C p ↔ finish≤p) := by
  have a : gain A p-gain B p=p*(2-2*p+Real.sqrt 2)*(start-p) := by
    unfold gain A B start;push_cast
    linear_combination (p/2)*Real.sq_sqrt (show (0:ℝ)≤2 by norm_num)
  have b : gain B p-gain C p=p*((5+Real.sqrt 13)/2-p)*(finish-p) := by
    unfold gain B C finish;push_cast
    linear_combination (p/4)*Real.sq_sqrt (show (0:ℝ)≤13 by norm_num)
  have x : 0<p*(2-2*p+Real.sqrt 2) := mul_pos h (by linarith [show (0:ℝ)<Real.sqrt 2 by positivity])
  have y : 0<p*((5+Real.sqrt 13)/2-p) := mul_pos h (by linarith [Real.sqrt_nonneg 13])
  have sign (a b s u : ℝ) (v : a-b=u*(s-p)) (w : 0<u) :
      (b≤a ↔ p≤s) ∧ (a≤b ↔ s≤p) := by
    constructor
    · rw [←sub_nonneg,v,mul_nonneg_iff_of_pos_left w,sub_nonneg]
    · rw [←sub_nonpos,v,←mul_zero u, mul_le_mul_iff_of_pos_left w,sub_nonpos]
  exact ⟨(sign _ _ _ _ a x).1,(sign _ _ _ _ a x).2,sign _ _ _ _ b y⟩

theorem attained (p : ℝ) : ∃ e f g : Chord 7, legal e ∧ legal f ∧ legal g ∧
    idx e < idx f ∧ idx f < idx g ∧ data e f g=winner p := by
  unfold winner
  split
  · exact ⟨(0,5),(1,5),(1,6),by exact (show 0+1<5 by decide),by exact (show 1+1<5 by decide),
      by exact (show 1+1<6 by decide),by decide,by decide,witnesses.1⟩
  split
  · refine ⟨(0,4),(1,5),(1,6),?_,?_,?_,?_,?_,witnesses.2.1⟩ <;> first | (unfold legal;decide) | decide
  · refine ⟨(0,4),(0,5),(2,6),?_,?_,?_,?_,?_,witnesses.2.2.1⟩ <;> first | (unfold legal;decide) | decide

theorem optimum (e f g : Chord 7) (i : legal e) (j : legal f) (k : legal g)
    (a : idx e < idx f) (b : idx f < idx g) {p : ℝ} (h : 0<p) (l : p≤1) :
    gain (data e f g) p≤gain (winner p) p := by
  obtain ⟨u,v,x,y⟩ := crossing h l
  have d := frontier e f g i j k a b
  have lift (m : Data) (u : gain A p≤gain m p) (v : gain B p≤gain m p) (w : gain C p≤gain m p) :
      gain (data e f g) p≤gain m p := by
    rcases d with r|r|r
    · exact (savings _ _ r h.le l).trans u
    · exact (savings _ _ r h.le l).trans v
    · exact (savings _ _ r h.le l).trans w
  unfold winner;split
  · next r => exact lift A le_rfl (u.mpr r) ((x.mpr (r.trans order.2.1.le)).trans (u.mpr r))
  · next r =>
    split
    · next t => exact lift B (v.mpr (le_of_not_ge r)) le_rfl (x.mpr t)
    · next t => exact lift C ((v.mpr (le_of_not_ge r)).trans (y.mpr (le_of_not_ge t))) (y.mpr (le_of_not_ge t)) le_rfl

theorem reentry (p : ℝ) :
    gain (data (n:=7) (0,3) (0,6) (1,4)) p-gain (data (n:=7) (0,2) (1,5) (2,5)) p =
    p*(1-5*p+5*p^2) := by
  rw [witnesses.2.2.2.1,witnesses.2.2.2.2]
  unfold gain;push_cast;ring

#print axioms order
#print axioms by_states
#print axioms crossing
#print axioms attained
#print axioms optimum
#print axioms reentry
end Triple
