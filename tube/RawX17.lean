import PairForm17
set_option autoImplicit false
set_option maxHeartbeats 30000000
namespace LimitPath
noncomputable section
variable {a b c d s x y z l r : ℝ} 

def rawX17 (l r x y z s : ℝ) :=
  tails17 l+tails17 r+gap17 x+gap17 y+gap17 z+
  s*(8*l*r - 6*l*s + 4*l*(x+y+z) - 6*r*s + 4*r*(x+y+z) + 5*s^2 - 5*s*(x+y+z) + x^2 + 4*x*y + 4*x*z + y^2 + 4*y*z + z^2)/4

theorem rawX_bound17 (hl : 0≤l) (hr : 0≤r) (hx : 0≤x) (hy : 0≤y) (hz : 0≤z)
    (m : l+r+x+y+z=1) (ss : s=min x (min y z)) :
    low17 ≤ rawX17 l r x y z s := by
  have ns : 0≤s:=by rw [ss];exact le_min hx (le_min hy hz)
  have h : l+r+3*s≤1:=by
    have i:=ss.le
    rw [le_min_iff,le_min_iff] at i
    linarith
  have rr : r=1-l-x-y-z:=by linarith
  subst r
  rw [ss]
  rcases min_choice x (min y z) with j|j
  · rw [j]
    apply le_trans (cross_bound17 (L:=l+(1-l-x-y-z)) (s:=x) ((l-(1-l-x-y-z))/2) ((y-z)/2) (by linarith) (by linarith) (by linarith))
    apply le_of_eq
    unfold cross17 base17 rawX17 tails17 gap17
    ring
  · rw [j]
    rcases min_choice y z with k|k
    · rw [k]
      apply le_trans (cross_bound17 (L:=l+(1-l-x-y-z)) (s:=y) ((l-(1-l-x-y-z))/2) ((x-z)/2) (by linarith) (by linarith) (by linarith))
      apply le_of_eq
      unfold cross17 base17 rawX17 tails17 gap17
      ring
    · rw [k]
      apply le_trans (cross_bound17 (L:=l+(1-l-x-y-z)) (s:=z) ((l-(1-l-x-y-z))/2) ((x-y)/2) (by linarith) (by linarith) (by linarith))
      apply le_of_eq
      unfold cross17 base17 rawX17 tails17 gap17
      ring

#print axioms rawX_bound17
end
end LimitPath
