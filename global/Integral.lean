import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000
noncomputable section
namespace Reentry
open Finset

/-- A quadratic in the ordinary power basis. -/
structure Quad where
  a : ℤ
  b : ℤ
  c : ℤ

namespace Quad
def val (f : Quad) (p : ℝ) := (f.a:ℝ)*p^2+f.b*p+f.c
def slope (f : Quad) (p : ℝ) := 2*(f.a:ℝ)*p+f.b
def disc (f : Quad) : ℤ := f.b^2-4*f.a*f.c
def gap (f g : Quad) : Quad := ⟨f.a-g.a,f.b-g.b,f.c-g.c⟩

theorem val_gap (f g : Quad) (x : ℝ) :
    (f.gap g).val x = f.val x - g.val x := by
  simp only [val,gap,Int.cast_sub];ring

theorem slope_gap (f g : Quad) (x : ℝ) :
    (f.gap g).slope x = f.slope x - g.slope x := by
  simp only [slope,gap,Int.cast_sub];ring

theorem identity (f : Quad) (x : ℝ) :
    (f.disc:ℝ) = f.slope x ^ 2 - 4*f.a*f.val x := by
  simp only [disc,val,slope,Int.cast_sub,Int.cast_mul,Int.cast_pow,Int.cast_ofNat];ring

theorem int_bound {f : Quad} (h : 0 < (f.disc:ℝ)) : (1:ℝ) ≤ f.disc := by
  have q : 0 < f.disc := by exact_mod_cast h
  exact_mod_cast (show 1 ≤ f.disc by omega)

variable {f : Quad} {x y z : ℝ}

theorem inc (h : x<y) (l : f.val x < f.val y) :
    0 < f.slope x + f.slope y := by
  have id : (y-x)*(f.slope x + f.slope y) = 2*(f.val y-f.val x) := by unfold slope val;ring
  exact pos_of_mul_pos_right (id.symm ▸ (show 0<2*(f.val y-f.val x) by linarith)) (sub_nonneg.mpr h.le)

theorem dec (h : x<y) (l : f.val y < f.val x) :
    f.slope x + f.slope y < 0 := by
  have id : (y-x)*(f.slope x + f.slope y) = 2*(f.val y-f.val x) := by unfold slope val;ring
  by_contra! u
  have q := mul_nonneg (sub_nonneg.mpr h.le) u
  rw [id] at q;linarith

theorem up (h : x≤y) (ha : 0≤(f.a:ℝ)) : f.slope x ≤ f.slope y := by
  unfold slope; nlinarith only [mul_nonneg ha (sub_nonneg.mpr h)]

theorem down (h : x≤y) (ha : (f.a:ℝ)≤0) : f.slope y ≤ f.slope x := by
  unfold slope; nlinarith only [mul_nonpos_of_nonpos_of_nonneg ha (sub_nonneg.mpr h)]

theorem crossing (h : x<y) (l : f.val x<0) (r : 0<f.val y) :
    1 ≤ f.slope x ∨ 1 ≤ f.slope y := by
  have s := inc h (l.trans r)
  rcases lt_trichotomy (f.a:ℝ) 0 with a|a|a
  · left
    have p : 0<f.slope x := by linarith only [s,down h.le a.le]
    have d : 0<(f.disc:ℝ) := by
      rw [identity f y]
      nlinarith only [sq_nonneg (f.slope y),mul_neg_of_neg_of_pos a r]
    have q := int_bound d
    rw [identity f x] at q
    nlinarith only [q,mul_pos_of_neg_of_neg a l,p]
  · left
    have u : (0:ℝ)<f.b := by unfold slope at s;rw [a] at s;linarith
    have b : 0<f.b := by exact_mod_cast u
    have t : (1:ℝ)≤f.b := by exact_mod_cast (show 1≤f.b by omega)
    unfold slope;rw [a];linarith
  · right
    have p : 0<f.slope y := by linarith only [s,up h.le a.le]
    have d : 0<(f.disc:ℝ) := by
      rw [identity f x]
      nlinarith only [sq_nonneg (f.slope x),mul_neg_of_pos_of_neg a l]
    have q := int_bound d
    rw [identity f y] at q
    nlinarith only [q,mul_pos a r,p]

theorem excursion (h : x<y) (k : y<z)
    (l : f.val x≤0) (m : 0<f.val y) (r : f.val z≤0) :
    1 ≤ -(f.a:ℝ)*(z-x) := by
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
  unfold slope at lv rv;linarith only [lv,rv]

end Quad
#print axioms Quad.crossing
#print axioms Quad.excursion
end Reentry

