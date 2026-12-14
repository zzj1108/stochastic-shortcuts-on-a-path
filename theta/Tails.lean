import Gain
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace LimitPath
noncomputable section
open intervalIntegral

theorem ends_bound {l s t : ℝ} (hl : 0≤l) (hm : l≤1-l) {f : ℝ→ℝ} (hf : Continuous f)
    (h : ∀ x, 0≤f x) (a : ∀ x, 0≤x → x≤l → s≤f x) (b : ∀ x, 1-l≤x → x≤1 → t≤f x) :
    l*s+l*t ≤ unit f := by
  have lower {i j z : ℝ} (hij : i≤j) (p : ∀ x, i≤x → x≤j → z≤f x) :
      (j-i)*z ≤ ∫ x in i..j, f x := by
    have w : (∫ _x in i..j, z) ≤ ∫ x in i..j, f x :=
      integral_mono_on hij (continuous_const.intervalIntegrable _ _) (hf.intervalIntegrable _ _)
        fun x hx=>p x hx.1 hx.2
    rwa [integral_const,smul_eq_mul] at w
  rw [split3 _ hf l (1-l)]
  linarith only [lower hl a,lower (show 1-l≤1 by linarith) b,lower hm (fun x _ _=>h x)]

/-- Guaranteed savings on two rectangles of opposite ends. -/
theorem rectangles {l s : ℝ} (hl : 0≤l) (hm : l≤1-l) {d e : D}
    (hd : Regular d) (he : Regular e) (pd : Pseudo d) (pe : Pseudo e)
    (h : ∀ x y, e x y≤d x y)
    (r : ∀ x y, x≤l → 1-l≤y → e x y+s≤d x y) :
    area e + 2*l^2*s ≤ area d := by
  let f := fun x y=>d x y-e x y
  have m (x y : ℝ) : 0≤f x y := sub_nonneg.mpr (h x y)
  have c (x : ℝ) : Continuous (f x) := (hd.row x).cont.sub (he.row x).cont
  have eq (x : ℝ) : unit (f x) = unit (d x)-unit (e x) := by
    unfold unit f
    exact integral_sub ((hd.row x).cont.intervalIntegrable _ _) ((he.row x).cont.intervalIntegrable _ _)
  let g := fun x=>unit (d x)-unit (e x)
  have a (x : ℝ) : 0≤g x := by
    change 0≤unit (d x)-unit (e x)
    rw [← eq]
    simpa using ends_bound hl hm (c x) (m x) (fun y _ _=>m x y) (fun y _ _=>m x y)
  have left (x : ℝ) (_ : 0≤x) (hx : x≤l) : l*s≤g x := by
    have q (y : ℝ) (hy : 1-l≤y) (_ : y≤1) : s≤f x y := by
      unfold f;linarith only [r x y hx hy]
    have z := ends_bound hl hm (c x) (m x) (fun y _ _=>m x y) q
    dsimp [g];rw [← eq];simpa using z
  have right (x : ℝ) (hx : 1-l≤x) (_ : x≤1) : l*s≤g x := by
    have q (y : ℝ) (_ : 0≤y) (hy : y≤l) : s≤f x y := by
      unfold f;rw [pd.sym x y,pe.sym x y];linarith only [r y x hy hx]
    have z := ends_bound hl hm (c x) (m x) q (fun y _ _=>m x y)
    dsimp [g];rw [← eq];simpa using z
  have z := ends_bound hl hm (hd.rows.cont.sub he.rows.cont) a left right
  have q : unit g=area d-area e := integral_sub (hd.rows.cont.intervalIntegrable _ _)
    (he.rows.cont.intervalIntegrable _ _)
  change l*(l*s)+l*(l*s) ≤ unit g at z
  linarith only [q,z]
#print axioms rectangles
end
end LimitPath
