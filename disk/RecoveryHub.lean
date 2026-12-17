import LowOrbit
set_option autoImplicit false
set_option maxHeartbeats 6000000
namespace LimitPath
noncomputable section
variable {a x y z p q : ℝ} {u : Trio}

theorem negative_inside (ha : 0<a) (ax : a<x) (xy : x<y) (ht : y<1)
    (f : gr a y=0) : gr a x<0 := by
  have r : gr a a<0:=by
    unfold gr
    linarith only [mul_pos ha (show 0<1-a by linarith)]
  have s:=mul_neg_of_pos_of_neg (sub_pos.mpr xy) r
  have t : (x-a)*gr a y=0:=by rw [f,mul_zero]
  have k:=mul_pos (mul_pos (sub_pos.mpr ax) (sub_pos.mpr xy)) (sub_pos.mpr (ax.trans xy))
  apply lt_of_mul_lt_mul_left _ (sub_nonneg.mpr (ax.trans xy).le)
  unfold gr at s t ⊢
  linarith only [s,t,k]

theorem adjacent_slope (o : Interior a x y z) (f : gr a y=0)
    (g : gr x y+gl y z=0) : gl x z<gl x y := by
  obtain ⟨ha,ax,xy,yz,hz⟩:=o
  have h : (y-x-(z-y))*(1-3*(z-x)/4)=0:=by unfold gr gl at g;linarith only [g]
  have m:=sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right (show 1-3*(z-x)/4≠0 by linarith))
  have j : 2*y*(1-y)≤1/3 := by
    unfold gr at f
    linarith only [f,sq_nonneg (y-a-2/3)]
  have t : y-x<1/4:=by
    by_contra! k
    have g:=mul_nonneg (show 0≤y-1/4 by linarith) (show 0≤3/4-y by linarith)
    linarith only [g,j]
  have w:=mul_pos (sub_pos.mpr yz) (show 0<1-3*((y-x)+(z-x))/4 by linarith)
  unfold gl
  linarith only [w]

theorem recover_outer (o : Interior a x y z) (a1 : 0<p) (a2 : p≤1) (b1 : 0<q) (b2 : q≤1)
    (c : Critical p a x y z) (d : Critical q a x y z) : p=q := by
  by_contra ne
  obtain ⟨_,m,n,_⟩:=c
  obtain ⟨_,w,k,_⟩:=d
  unfold gy at n k
  have t : (p-q)*(gr x y+gl y z-gr a y)=0:=by linarith only [n,k]
  have u:=(mul_eq_zero.mp t).resolve_left (sub_ne_zero.mpr ne)
  have f : gr a y=0:=by
    linarith only [n,show p*(gr x y+gl y z-gr a y)=0 by rw [u,mul_zero]]
  have v:=adjacent_slope o f (by linarith only [u,f])
  obtain ⟨ha,ax,xy,yz,hz⟩:=o
  have j:=negative_inside ha ax xy (yz.trans hz) f
  unfold gx at m w
  have l : (p-q)*(gl x y+(1-p-q)*gl x z)=0:=by linarith only [m,w]
  have r:=(mul_eq_zero.mp l).resolve_left (sub_ne_zero.mpr ne)
  have s : 0<p*q*gl x z:=by
    linarith only [m,j,show p*(gl x y+(1-p-q)*gl x z)=0 by rw [r,mul_zero]]
  have e:=pos_of_mul_pos_right s (mul_pos a1 b1).le
  linarith only [r,v,mul_nonneg (show 0≤2-p-q by linarith) e.le]

theorem no_return_low (hp : Narrow p) (o : Best u p) (g : 0<q) (t : q≤1) (s : Best u q) :
    p=q := by
  obtain ⟨a,x,y,z,r,h⟩:=locate hp o
  exact recover_outer h.1 hp.1 (by linarith [hp.2]) g t
    (stationary hp.1 h.1 h.2.1) (stationary g h.1 (r.transfer h.1 s))
#print axioms recover_outer
#print axioms no_return_low
end
end LimitPath
