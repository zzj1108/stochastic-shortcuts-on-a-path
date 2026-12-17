import Cost22
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 7000
noncomputable section
namespace Reentry.Exchange
open Path Shortcuts Finset
variable {n : ℕ}

variable {e a b : Chord n} {p : ℝ} {w : ℕ}

def close (w : ℕ) (x y : Fin n) : Prop := x.val≤y.val+w ∧ y.val≤x.val+w

theorem near (es : Net n) {x y : Fin n} (h : close w x y) : gdist es x y≤w := by
  unfold close at h
  have t:=backbone es x y
  omega

theorem direct (es : Net n) {x y : Fin n} (h : links es x y) : gdist es x y≤1 :=
  (shortest es x y).2 _ (Walk.cons h (Walk.nil y))

theorem bypass_one (l : close w e.1 a.1) (r : close w e.2 a.2) :
    residual e [a] ≤ 2*w+1 := by
  have h := direct [a] (member a [a] (by simp)).1
  have i:=near [a] l
  have j:=near [a] (x:=a.2) (y:=e.2) (And.symm r)
  have k:=tri [a] e.1 a.1 e.2
  have t:=tri [a] a.1 a.2 e.2
  unfold residual;omega

theorem route (es : Net n) {i j x y z t : Fin n}
    (l : close w i x) (r : close w y z) (q : close w t j)
    (d : links es x y) (f : links es z t) : gdist es i j≤3*w+2 := by
  have g:=direct _ d
  have h:=direct _ f
  have u:=near es l
  have v:=near es r
  have a:=near es q
  have j₁:=tri es i x j
  have j₂:=tri es x y j
  have j₃:=tri es y z j
  have j₄:=tri es z t j
  omega

def regime (n w : ℕ) (p : ℝ) : Prop :=
  294*(w:ℝ)+107≤(98*p-97)*n

theorem exclude_parallel (opt : Optimal e a b p) (hp:0<p) (hu:p≤1) (hn:7≤n)
    (high : regime n w p) (l : close w e.1 a.1) (r : close w e.2 a.2) : False := by
  have d:=bypass_one l r
  have j : excess e [a] ≤ 2*(w:ℝ) := by
    unfold excess;exact_mod_cast (show residual e [a]-1 ≤ 2*w by omega)
  have h : (↑(span e-1):ℝ)≤n := by
    exact_mod_cast (show span e-1≤n by unfold span;omega)
  have k:=(high_cycle opt hp hu hn).2
  unfold regime at high
  linarith only [k,high,mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hu),
    mul_le_mul_of_nonneg_left j hp.le,mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg (α:=ℝ) w),
    Nat.cast_nonneg (α:=ℝ) w]

theorem exclude_triangle (opt : Optimal e a b p) (hp:0<p) (hu:p≤1) (hn:7≤n)
    (high : regime n w p) (short : 2*span e≤n+w)
    (detour : residual e [a,b]≤3*w+2) : False := by
  have j : excess e [a,b] ≤ 3*(w:ℝ)+1 := by
    unfold excess;exact_mod_cast (show residual e [a,b]-1≤3*w+1 by omega)
  have h : (↑(span e-1):ℝ)≤(n:ℝ)/2+3*w+1 := by
    have y:2*(↑(span e-1):ℝ)≤n+(w:ℝ) := by
      exact_mod_cast (show 2*(span e-1)≤n+w by omega)
    linarith [Nat.cast_nonneg (α:=ℝ) w]
  have l:0≤1-p^2:=by nlinarith
  have k:=(high_cycle opt hp hu hn).1
  unfold regime at high
  linarith only [k,high,mul_le_mul_of_nonneg_left h l,
    mul_le_mul_of_nonneg_left j (sq_nonneg p),mul_nonneg (sq_nonneg (1-p)) (Nat.cast_nonneg (α:=ℝ) n)]

#print axioms bypass_one
#print axioms route
#print axioms exclude_parallel
#print axioms exclude_triangle
end Reentry.Exchange
