import Gradient
import Normalize
set_option autoImplicit false
set_option maxHeartbeats 6000000
namespace LimitPath
noncomputable section
variable {u : Trio} {a x y z p q : ℝ}
theorem short_slope (h : 3/4<x) (k : x<y) (l : y<4/5) : 1/4≤gl x y ∧ gl x y≤1 := by
  have m : 0<y-x:=sub_pos.mpr k
  have n : y-x≤1/20:=by linarith
  have t := mul_nonneg (by linarith : 0≤x-3/4) (by linarith : 0≤4/5-x)
  unfold gl
  constructor
  · nlinarith [sq_nonneg (y-x)]
  · nlinarith [sq_nonneg (x-1/2)]

theorem slope_factor (hp : Tiny p) (h : Canonical p a x y z) (l : q≤1) :
    0<gl x y+(1-p-q)*gl x z := by
  obtain ⟨_,m,n⟩:=strict_gaps hp h.left h.short h.middle h.long
  obtain ⟨_,_,xy,yz,_⟩:=h.inside
  have g:=(short_slope m xy (yz.trans n)).1
  have e:=short_slope m (xy.trans yz) n
  linarith only [g,mul_le_mul_of_nonneg_left e.2 hp.1.le,hp.2,
    mul_nonneg (sub_nonneg.mpr l) (show 0≤gl x z by linarith [e.1])]

theorem recover (hp : Tiny p) (h : Canonical p a x y z) (h0 : 0<q) (h1 : q≤1)
    (o : Best (triple a x y z) q) : q=p := by
  have m:=(stationary hp.1 h.inside h.best).2.1
  have n:=(stationary h0 h.inside o).2.1
  unfold gx at m n
  have g : (q-p)*(gl x y+(1-p-q)*gl x z)=0 := by linarith only [m,n]
  exact sub_eq_zero.mp ((mul_eq_zero.mp g).resolve_right (slope_factor hp h h1).ne')

theorem probability_unique (hp : Tiny p) (ho : Best u p) (h0 : 0<q) (h1 : q≤1)
    (o : Best u q) : q=p := by
  obtain ⟨a,x,y,z,r,g⟩:=normalize_triple hp ho
  exact recover hp g h0 h1 (r.transfer g.inside o)

theorem strict_loss (hp : Tiny p) (ho : Best u p) (h0 : 0<q) (h1 : q≤1)
    (ne : q≠p) {v : Trio} (o : Best v q) : energy v q<energy u q := by
  apply lt_of_le_of_ne (o.2 u ho.1)
  intro e
  exact ne (probability_unique hp ho h0 h1 ⟨ho.1,fun w h=>by rw [← e];exact o.2 w h⟩)
#print axioms probability_unique
#print axioms strict_loss
end
end LimitPath
