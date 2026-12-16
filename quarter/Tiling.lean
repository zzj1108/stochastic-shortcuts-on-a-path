import TentCost
set_option autoImplicit false
set_option maxHeartbeats 12000000
namespace LimitPath
noncomputable section
open intervalIntegral
variable {a b c d s x y : ℝ} {m : D}

theorem straight_area : area base=1/3 := by
  have row (x : ℝ) (u : 0≤x) (v : x≤1) : unit (base x)=x^2+(-1)*x+1/2 := by
    have l : iv 0 x (base x)=iv 0 x (fun y=>(-1)*y+x) := by
      apply on_segment u
      intro y _ h
      rw [base,abs_of_nonneg (sub_nonneg.mpr h)]
      ring
    have r : iv x 1 (base x)=iv x 1 (fun y=>1*y+(-x)) := by
      apply on_segment v
      intro y h _
      rw [base,abs_of_nonpos (sub_nonpos.mpr h)]
      ring
    change iv 0 1 (base x)=_
    rw [iv_add (line_reg.row x).cont 0 x 1,l,r,affine_iv,affine_iv]
    ring
  have e : area base = ∫ x in (0:ℝ)..1, x^2+((-1)*x+1/2) := by
    apply on_segment (by norm_num)
    intro x u v
    rw [row x u v];ring
  rw [e,integral_add (f:=fun x:ℝ=>x^2) (g:=fun x:ℝ=>(-1)*x+1/2)
    (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _),
    integral_pow]
  change _ + iv 0 1 (fun x=>(-1)*x+1/2) = _
  rw [affine_iv];norm_num

theorem Net.tile_cut {u : ℝ} (n : Net m) (l : c≤u) (r : u≤d) (h : d-c≤1) :
    tile m a b c d=tile m a b c u+tile m a b u d := by
  have e : panel m c d=(fun z=>panel m c u z+panel m u d z) :=
    funext fun z=>iv_add (n.reg.row z).cont c u d
  unfold tile
  rw [e]
  exact integral_add ((n.panel_cont l (by linarith)).intervalIntegrable _ _)
    ((n.panel_cont r (by linarith)).intervalIntegrable _ _)

def band15 (m : D) (x y a b c d : ℝ) :=
  tile m x y 0 a+tile m x y a b+tile m x y b c+tile m x y c d+tile m x y d 1

theorem Net.area_cut (n : Net m) (o : Ordered4 a b c d) :
    area m=band15 m 0 a a b c d+band15 m a b a b c d+band15 m b c a b c d+
      band15 m c d a b c d+band15 m d 1 a b c d := by
  obtain ⟨g,i,j,k,l⟩:=o
  have h (u v : ℝ) : iv u v (panel m 0 1)=band15 m u v a b c d := by
    change tile m u v 0 1=_
    rw [n.tile_cut (show 0≤d by linarith) l (by norm_num),
      n.tile_cut (show 0≤c by linarith) k (by linarith),
      n.tile_cut (show 0≤b by linarith) j (by linarith),
      n.tile_cut g i (by linarith)]
    rfl
  change iv 0 1 (panel m 0 1)=_
  have t : Continuous (panel m 0 1):=n.panel_cont (by norm_num) (by norm_num)
  rw [iv_add t 0 d 1,iv_add t 0 c d,iv_add t 0 b c,iv_add t 0 a b,h,h,h,h,h]
#print axioms straight_area
#print axioms Net.area_cut
end
end LimitPath
