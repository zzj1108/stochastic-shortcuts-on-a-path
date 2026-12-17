import VariationHub
set_option autoImplicit false
set_option maxHeartbeats 6000000
namespace LimitPath
noncomputable section
variable {a x y z p t : ℝ}

theorem gapD_pos (h : 0<t) (k : t≤1) : 0<t-3*t^2/4 := by
  linarith only [h,mul_le_mul_of_nonneg_left k h.le]
theorem gapD_nn (h : 0≤t) (k : t≤1) : 0≤t-3*t^2/4 := by
  linarith only [h,mul_le_mul_of_nonneg_left k h]

theorem gx_above (hp : 0<p) (hq : p<1) (ha : 0≤a) (ax : a<x) (xz : x≤z) (hz : z≤1) :
    gy p a x x z<gx p a x x z := by
  have d:=gapD_pos (sub_pos.mpr ax) (by linarith)
  have e:=gapD_nn (sub_nonneg.mpr xz) (by linarith)
  have m:=mul_nonneg (show 0≤2*x*(1-x) by
    exact mul_nonneg (by linarith) (by linarith)) (sub_nonneg.mpr hq.le)
  unfold gx gy gr gl
  linarith only [mul_pos hp d,mul_nonneg hp.le m,mul_nonneg (sq_nonneg p) e]

theorem gy_above (hp : 0<p) (hq : p<1) (ha : 0≤a) (ax : a<x) (xy : x≤y) (hy : y≤1) :
    gz p a x y y<gy p a x y y := by
  have d:=gapD_pos (show 0<y-a by linarith) (by linarith)
  have e:=gapD_nn (sub_nonneg.mpr xy) (by linarith)
  have f:=mul_nonneg (show 0≤y by linarith) (sub_nonneg.mpr hy)
  unfold gy gz gr gl
  linarith only [mul_pos (mul_pos hp (sub_pos.mpr hq)) d,
    mul_nonneg hp.le f,mul_nonneg (sq_nonneg p) e]

theorem strict_top (hp : 0<p) (hq : p<1) (o : Ordered4 a x y z)
    (ax : a<x) (v : Best (triple a x y z) p) : z<1 := by
  obtain ⟨h,l,m,r,t⟩:=o
  rcases t.lt_or_eq with d|rfl
  · exact d
  have g : 0<gz p a x y 1 := by
    have d:=gapD_pos (show 0<1-a by linarith) (by linarith)
    have e:=gapD_nn (show 0≤1-x by linarith) (by linarith)
    have f:=gapD_nn (show 0≤1-y by linarith) (by linarith)
    unfold gz gr
    linarith only [mul_pos (pow_pos (sub_pos.mpr hq) 2) d,mul_nonneg hp.le f,
      mul_nonneg (mul_nonneg hp.le (sub_nonneg.mpr hq.le)) e]
  have j:=variation_hub hp ⟨h,l,m,r,le_rfl⟩ v
  rcases r.lt_or_eq with q|rfl
  · linarith only [g,j 0 0 0 (-1) (by intro h';linarith) (by intro h';linarith)
      (by intro h';linarith) (by intro h';linarith) (by intro h';linarith)]
  have b:=gy_above hp hq h ax m le_rfl
  rcases m.lt_or_eq with q|rfl
  · linarith only [g,b,j 0 0 (-1) (-1) (by intro h';linarith) (by intro h';linarith)
      (by intro h';linarith) (by intro h';linarith) (by intro h';linarith)]
  linarith only [g,b,gx_above hp hq h ax le_rfl le_rfl,
    j 0 (-1) (-1) (-1) (by intro h';linarith) (by intro h';linarith)
      (by intro h';linarith) (by intro h';linarith) (by intro h';linarith)]

theorem strict_sites (hp : 0<p) (hq : p<1) (o : Ordered4 a x y z)
    (ax : a<x) (v : Best (triple a x y z) p) : Interior a x y z := by
  have ez:=strict_top hp hq o ax v
  have j:=variation_hub hp o v
  obtain ⟨h,l,m,r,t⟩:=o
  have a0 : 0<a := by
    rcases h.lt_or_eq with d|d
    · exact d
    subst a
    have w:=j 1 0 0 0 (by intro h';linarith) (by intro h';linarith)
      (by intro h';linarith) (by intro h';linarith) (by intro h';linarith)
    simp only [mul_one,mul_zero,add_zero,ga,gl] at w
    linarith only [w,gapD_pos ax (by linarith),mul_nonneg (sub_nonneg.mpr hq.le)
      (gapD_nn (show 0≤y by linarith) (by linarith)),mul_nonneg (sq_nonneg (1-p))
      (gapD_nn (show 0≤z by linarith) t)]
  have xy : x<y := by
    rcases m.lt_or_eq with d|d
    · exact d
    subst y
    rcases r.lt_or_eq with f|e
    · linarith only [gx_above hp hq h ax r t,j 0 (-1) 1 0 (by intro h';linarith) (by intro h';linarith)
        (by intro h';linarith) (by intro h';linarith) (by intro h';linarith)]
    subst z
    linarith only [gx_above hp hq h ax le_rfl t,gy_above hp hq h ax le_rfl t,
      j 0 (-1) 0 1 (by intro h';linarith) (by intro h';linarith)
        (by intro h';linarith) (by intro h';linarith) (by intro h';linarith)]
  refine ⟨a0,ax,xy,?_,ez⟩
  rcases r.lt_or_eq with d|d
  · exact d
  subst z
  linarith only [gy_above hp hq h ax m t,j 0 0 (-1) 1 (by intro h';linarith) (by intro h';linarith)
    (by intro h';linarith) (by intro h';linarith) (by intro h';linarith)]
#print axioms strict_sites
end
end LimitPath
