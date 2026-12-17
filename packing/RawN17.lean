import PairForm17
set_option autoImplicit false
set_option maxHeartbeats 30000000
namespace LimitPath
noncomputable section
variable {a b c d s x y z l r : ℝ} 

def rawN17 (l r x y z s : ℝ) :=
  tails17 l+tails17 r+gap17 x+gap17 y+gap17 z+
  s*(-4*l*s + 4*l*x + 8*l*y + 4*l*z - 4*r*s + 4*r*x + 8*r*y + 4*r*z + 2*s^2 - 3*s*x - 4*s*y - 3*s*z + x^2 + 4*x*y + 4*x*z + 4*y*z + z^2)/4

theorem rawN_bound17 (hl : 0≤l) (hr : 0≤r) (hx : 0≤x) (hy : 0≤y) (hz : 0≤z)
    (m : l+r+x+y+z=1) (ss : s=min x z) :
    low17 ≤ rawN17 l r x y z s := by
  have ns : 0≤s:=by rw [ss];exact le_min hx hz
  have h : l+r+s≤1:=by linarith [ss.trans_le (min_le_left _ _)]
  have rr : r=1-l-x-y-z:=by linarith
  subst r
  rw [ss]
  rcases min_choice x z with j|j
  · rw [j]
    apply le_trans (nest_bound17 (L:=l+(1-l-x-y-z)) (s:=x) ((l-(1-l-x-y-z))/2) ((y-z)/2) (by linarith) (by linarith) (by linarith))
    apply le_of_eq
    unfold nest17 base17 rawN17 tails17 gap17
    ring
  · rw [j]
    apply le_trans (nest_bound17 (L:=l+(1-l-x-y-z)) (s:=z) ((l-(1-l-x-y-z))/2) ((y-x)/2) (by linarith) (by linarith) (by linarith))
    apply le_of_eq
    unfold nest17 base17 rawN17 tails17 gap17
    ring

#print axioms rawN_bound17
end
end LimitPath
