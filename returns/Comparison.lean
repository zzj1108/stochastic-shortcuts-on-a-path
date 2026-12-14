import TailData
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000
noncomputable section
namespace Reentry
open Finset

def price (x : ℝ) := x/(1+x)
def F (v : Profile) (x : ℝ) := (v.s:ℝ)+v.t*x+v.u*x^2

theorem price_range {x : ℝ} (h : 0<x) : 0<price x ∧ price x<1 := by
  unfold price;exact ⟨by positivity,(div_lt_one (by positivity)).mpr (by linarith)⟩

theorem price_rising {x y : ℝ} (h : 0<x) (w : x<y) : price x<price y := by
  have z := h.trans w
  unfold price;rw [div_lt_div_iff₀ (by positivity) (by positivity)];nlinarith

theorem convert_price (v : Profile) {x : ℝ} (h : 0<x) :
    v.gain (price x)=(x/(1+x)^3)*F v x := by
  unfold Profile.gain price F
  field_simp
  ring

theorem compare_price (v w : Profile) {x : ℝ} (h : 0<x) :
    v.gain (price x)<w.gain (price x) ↔ F v x<F w x := by
  rw [convert_price _ h,convert_price _ h]
  exact ⟨fun d=>lt_of_mul_lt_mul_left d (by positivity),
    fun d=>mul_lt_mul_of_pos_left d (by positivity)⟩

def Flips (v w : Profile) := ∃ p q r : ℝ, 0<p ∧ p<q ∧ q<r ∧ r<1 ∧
  w.gain p<v.gain p ∧ v.gain q<w.gain q ∧ w.gain r<v.gain r

theorem flips_of {v w : Profile} {x y z : ℝ} (p : 0<x) (q : x<y) (r : y<z)
    (l : 0<F v x-F w x) (m : F v y-F w y<0) (u : 0<F v z-F w z) : Flips v w :=
  ⟨price x,price y,price z,(price_range p).1,price_rising p q,price_rising (p.trans q) r,
    (price_range (p.trans (q.trans r))).2,(compare_price w v p).mpr (sub_pos.mp l),
    (compare_price v w (p.trans q)).mpr (sub_neg.mp m),
    (compare_price w v (p.trans (q.trans r))).mpr (sub_pos.mp u)⟩

namespace Tail
open Path
def c (L R : ℕ) : ℝ := 24+6*L+3*R+(L:ℝ)*R
def b (L R : ℕ) : ℝ := 16+3*L+2*R

theorem pair (L R : ℕ) (x : ℝ) :
    F (A L R) x-F (B L R) x= c L R-b L R*x+2*x^2 := by
  simp [F,A,B,blend,c,b];ring

theorem reversals (L R : ℕ) : Flips (A L R) (B L R) := by
  have l := Nat.cast_nonneg (α:=ℝ) L
  have r := Nat.cast_nonneg (α:=ℝ) R
  have z : 4<b L R := by unfold b;linarith
  apply flips_of (x:=1) (y:=b L R/4) (z:=b L R) (by norm_num) (by linarith) (by linarith)
  · rw [pair];unfold c b;nlinarith
  · rw [pair];unfold c b;nlinarith
  · rw [pair];unfold c b;nlinarith

def margin (v w : Profile) := w.s+19≤v.s ∧ w.t≤v.t+11 ∧ w.u+5≤v.u

theorem ahead {v w : Profile} (d : margin v w) {p : ℝ} (a : 0<p) (j : p<1) :
    w.gain p<v.gain p := by
  have hs : (w.s:ℝ)+19≤v.s := by exact_mod_cast d.1
  have ht : (w.t:ℝ)≤v.t+11 := by exact_mod_cast d.2.1
  have hu : (w.u:ℝ)+5≤v.u := by exact_mod_cast d.2.2
  rw [Profile.normalize,Profile.normalize,Profile.form,Profile.form]
  apply mul_lt_mul_of_pos_left _ a
  have u := mul_le_mul_of_nonneg_left hs (sq_nonneg (1-p))
  have t := mul_le_mul_of_nonneg_left ht (mul_nonneg a.le (sub_nonneg.mpr j.le))
  have w' := mul_le_mul_of_nonneg_left hu (sq_nonneg p)
  nlinarith only [u,t,w',sq_nonneg (70*p-49)]

theorem blocker (L R : ℕ) (h : 0<L+R) :
    ∃ v, feasible (size L R) v ∧ margin v (A L R) ∧ margin v (B L R) := by
  rcases le_or_gt L R with k|k
  · have a : L≤L*R := Nat.le_mul_of_pos_right L (by omega)
    refine ⟨E L R,realE L R,?_⟩
    simp only [margin,A,B,E,blend]
    omega
  · have a : R≤L*R := Nat.le_mul_of_pos_left R (by omega)
    refine ⟨D L R,realD L R,?_⟩
    simp only [margin,A,B,D,blend]
    omega

theorem separation (L R : ℕ) (h : 0<L+R) :
    Flips (A L R) (B L R) ∧
    ∃ v, feasible (size L R) v ∧ ∀ p : ℝ, 0<p → p<1 →
      (A L R).gain p<v.gain p ∧ (B L R).gain p<v.gain p := by
  obtain ⟨v,f,d,e⟩ := blocker L R h
  exact ⟨reversals L R,v,f,fun _ a j=>⟨ahead d a j,ahead e a j⟩⟩

#print axioms pair
#print axioms separation
end Tail
end Reentry
