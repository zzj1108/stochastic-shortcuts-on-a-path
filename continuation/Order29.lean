import Location29
set_option autoImplicit false
set_option maxHeartbeats 8000000
namespace LimitPath
noncomputable section
open Filter Topology

variable {a x y z p : ℝ}

theorem gr_mono29 (ha : 0≤a) (hz : 79/100≤z) (h : z≤y) : gr a z ≤ gr a y := by
  have t : 0≤ -1+5*(z+y)/4+3*a/2 := by linarith
  unfold gr
  linarith only [mul_nonneg (sub_nonneg.mpr h) t]

theorem no_reverse29 (hp : Range29 p) (h : Region29 a x y z) (c : Critical p a x y z) :
    y<z := by
  obtain ⟨l,_,k,_,s,t,r,w⟩:=h
  have pp:=hp.1
  have q : 0<1-p := by linarith [hp.2]
  by_contra! e
  have j : gl y z>0 := by
    unfold gl
    linarith only [e,sq_nonneg (z-y),mul_pos (show 0<y by linarith) (show 0<1-y by linarith)]
  have i : gr y z<0 := by
    unfold gr
    linarith only [e,sq_nonneg (z-y),mul_pos (show 0<z by linarith) (show 0<1-z by linarith)]
  have b:=mul_le_mul_of_nonneg_left (gr_mono29 (by linarith : 0≤a) r e) (sq_nonneg (1-p))
  have d:=mul_le_mul_of_nonneg_left (gr_mono29 (by linarith : 0≤x) r e) (mul_pos pp q).le
  obtain ⟨_,_,cy,cz⟩:=c
  have g:=congrArg (fun r=> (1-p)*r) cy
  dsimp only [gy] at g
  unfold gz at cz
  linarith only [g,cz,b,d,mul_pos (mul_pos pp q) j,mul_neg_of_pos_of_neg pp i]

theorem interior29 (hp : Range29 p) :
    Interior (hub29 p) (low29 p) (mid29 p) (high29 p) := by
  have t:=no_reverse29 hp (region29 hp) (critical29 hp)
  obtain ⟨a,b,c,d,_,_,_,e⟩:=region29 hp
  exact ⟨by linarith,by linarith,d,t,by linarith⟩

theorem order29 (hp : Range29 p) :
    Ordered4 (hub29 p) (low29 p) (mid29 p) (high29 p) := by
  obtain ⟨a,b,c,d,e⟩:=interior29 hp
  exact ⟨a.le,b.le,c.le,d.le,e.le⟩

#print axioms interior29
end
end LimitPath
