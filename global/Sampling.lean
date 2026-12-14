import Path
import Mathlib.Data.Real.Archimedean
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000
noncomputable section
namespace Reentry
namespace Quad
variable {f : Quad} {x y z : ℝ}

theorem margins (h : x<y) (k : y<z)
    (l : f.val x≤0) (m : 0<f.val y) (r : f.val z≤0) :
    (f.a:ℝ)<0 ∧ 1≤f.slope x ∧ f.slope z≤ -1 ∧ 0<f.disc := by
  have s := inc h (l.trans_lt m)
  have t := dec k (r.trans_lt m)
  have a : (f.a:ℝ)<0 := by
    by_contra! u;linarith only [s,t,up (h.trans k).le u]
  have d : 0<(f.disc:ℝ) := by
    rw [identity f y]
    nlinarith only [sq_nonneg (f.slope y),mul_neg_of_neg_of_pos a m]
  have lv : 1≤f.slope x := by
    have q := int_bound d; rw [identity f x] at q
    have p : 0<f.slope x := by linarith only [s,down h.le a.le]
    nlinarith only [q,mul_nonneg_of_nonpos_of_nonpos a.le l,p]
  have rv : f.slope z≤ -1 := by
    have q := int_bound d; rw [identity f z] at q
    have p : f.slope z<0 := by linarith only [t,down k.le a.le]
    nlinarith only [q,mul_nonneg_of_nonpos_of_nonpos a.le r,p]
  exact ⟨a,lv,rv,by exact_mod_cast d⟩

theorem end_negative (h : x<y) (k : y<z) (u : z<1)
    (l : f.val x≤0) (m : 0<f.val y) (r : f.val z≤0) : f.val 1 < 0 := by
  have g := margins h k l m r
  have id : 2*(f.val 1-f.val z)=(1-z)*(f.slope 1+f.slope z) := by unfold val slope;ring
  have d : f.slope 1 + f.slope z < 0 := by linarith only [g.2.2.1,down u.le g.1.le]
  linarith only [id,r,mul_neg_of_pos_of_neg (sub_pos.mpr u) d]

theorem exact_disc (h : x<y) (k : y<z)
    (l : f.val x≤0) (m : 0<f.val y) (r : f.val z≤0)
    (width : -(f.a:ℝ)*(z-x)≤1) : f.disc=1 := by
  obtain ⟨ha,lv,rv,d⟩ := margins h k l m r
  have p : f.slope x=1 := by unfold slope at lv rv ⊢;linarith only [width,lv,rv]
  have j : (f.disc:ℝ)≤1 := by
    rw [identity f x,p];nlinarith only [mul_nonneg_of_nonpos_of_nonpos ha.le l]
  have e : f.disc≤1 := by exact_mod_cast j
  omega

theorem square_obstruction (n : ℤ) (H : ℕ) : n^2 ≠ 12*(H:ℤ)-7 := by
  have e : (n*n)%3≠2 := by
    rw [Int.mul_emod n n 3]
    have : n%3=0 ∨ n%3=1 ∨ n%3=2 := by omega
    rcases this with u|u|u <;> rw [u] <;> decide
  rw [pow_two];omega
end Quad

variable {H : ℕ} {v w : Profile} {x y z : ℝ}

/-- A bounded loss cannot fit even into one closed mesh cell at denominator 3H-2. -/
theorem strict_width (a : Profile.allowed H v) (b : Profile.allowed H w)
    (pos : 0<x) (h : x<y) (k : y<z) (u : z<1)
    (l : w.gain x≤v.gain x) (m : v.gain y<w.gain y) (r : w.gain z≤v.gain z) :
    1 < (3*(H:ℝ)-2)*(z-x) := by
  let f := w.poly.gap v.poly
  rw [Profile.normalize,Profile.normalize] at l m r
  have fl : f.val x ≤ 0 := by
    rw [Quad.val_gap];exact sub_nonpos.mpr (le_of_mul_le_mul_left l pos)
  have fm : 0 < f.val y := by
    rw [Quad.val_gap];exact sub_pos.mpr (lt_of_mul_lt_mul_left m (pos.trans h).le)
  have fr : f.val z ≤ 0 := by
    rw [Quad.val_gap];exact sub_nonpos.mpr (le_of_mul_le_mul_left r (pos.trans (h.trans k)))
  have wv : w.u < v.u := by
    have e := Quad.end_negative h k u fl fm fr
    have eq : f.val 1 = (w.u:ℝ)-v.u := by
      simp [f,Quad.gap,Quad.val,Profile.poly];ring
    rw [eq] at e;exact_mod_cast sub_neg.mp e
  have ca : f.a = ((w.s:ℤ)-w.t+w.u)-((v.s:ℤ)-v.t+v.u) := rfl
  have sum : f.a+f.b+f.c=(w.u:ℤ)-v.u := by simp [f,Quad.gap,Profile.poly];ring
  unfold Profile.allowed at a b
  have limit : -f.a≤3*(H:ℤ)-2 := by omega
  have realLim : -(f.a:ℝ)≤3*(H:ℝ)-2 := by exact_mod_cast limit
  apply lt_of_not_ge; intro bad
  have short := (mul_le_mul_of_nonneg_right realLim (sub_nonneg.mpr (h.trans k).le)).trans bad
  have exactA : -f.a=3*(H:ℤ)-2 := by
    have z' : 3*(H:ℝ)-2≤-(f.a:ℝ) := by
      apply le_of_mul_le_mul_right _ (sub_pos.mpr (h.trans k))
      exact bad.trans (Quad.excursion h k fl fm fr)
    exact_mod_cast le_antisymm realLim z'
  have small : f.a+f.b+f.c= -1 := by omega
  have disc := Quad.exact_disc h k fl fm fr short
  have identity : (2*f.a+f.b)^2 = f.disc+4*f.a*(f.a+f.b+f.c) := by unfold Quad.disc;ring
  rw [small,disc] at identity
  apply Quad.square_obstruction (2*f.a+f.b) H
  linarith only [identity,exactA]

#print axioms strict_width
end Reentry
