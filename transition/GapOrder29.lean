import Order29
set_option autoImplicit false
set_option maxHeartbeats 8000000
namespace LimitPath
noncomputable section
open Filter Topology

variable {p a x y z : ℝ}

def slope29 (a x y : ℝ) := -1+5*(x+y)/4+3*a/2
def test29 (q a x y z : ℝ) :=
  3*q*(x-a)/2+2*q*(x+y-1)+4*(x+z-1)-slope29 a x y-q

theorem test_pos29 (hp : Range29 p) (h : Region29 a x y z) :
    0<test29 (1-p) a x y z := by
  obtain ⟨a0,a1,x0,w,y0,y1,z0,z1⟩:=h
  have b : 7/8 ≤ 1-p := by linarith [hp.2]
  have c:=mul_le_mul_of_nonneg_right b (show 0≤x-a by linarith)
  have d:=mul_le_mul_of_nonneg_right b (show 0≤x+y-1 by linarith)
  unfold test29 slope29
  linarith [hp.1]

theorem weighted_identity29 (p a x y z : ℝ) :
    let q:=1-p
    let l:=y-x
    let r:=z-y
    q*gx p a x y z - (1+q^2)*gy p a x y z + q*gz p a x y z =
      p*q*test29 q a x y z*l +
      q^2*slope29 a y z*(r-l) +
      5*q^2/4*(l+r)*l +
      p*(1+q)*(1-3*(l+r)/4)*(r-l) +
      3*p*q^2/4*(l+2*r)*l +
      p*q*(3*q*(x-a)/2+2*(x+z-1))*(r-l) := by
  simp only [gx,gy,gz,gl,gr,test29,slope29]
  ring

theorem gap_order29 (hp : Range29 p) (h : Region29 a x y z) (c : Critical p a x y z) :
    z-y<y-x := by
  have i:=test_pos29 hp h
  have j:=no_reverse29 hp h c
  obtain ⟨a0,a1,x0,w,y0,y1,z0,z1⟩:=h
  obtain ⟨_,u,v,k⟩:=c
  by_contra! b
  have pp:=hp.1
  have q : 0<1-p := by linarith [hp.2]
  have l:=sub_pos.mpr w
  have r:=sub_pos.mpr j
  have t:=sub_nonneg.mpr b
  have f : 0<slope29 a y z := by unfold slope29;linarith
  have g : 0<1-3*((y-x)+(z-y))/4 := by linarith
  have d : 0<x-a := by linarith
  have e : 0<x+z-1 := by linarith
  have a2 : 0 < (1-p)*gx p a x y z - (1+(1-p)^2)*gy p a x y z + (1-p)*gz p a x y z := by
    rw [weighted_identity29]
    positivity
  rw [u,v,k] at a2
  linarith only [a2]

theorem all_gaps29 (hp : Range29 p) :
    0<high29 p-mid29 p ∧ high29 p-mid29 p<mid29 p-low29 p ∧
    mid29 p-low29 p<low29 p-hub29 p := by
  obtain ⟨_,a,b,_,_,c,_,_⟩:=region29 hp
  exact ⟨sub_pos.mpr (interior29 hp).2.2.2.1,
    gap_order29 hp (region29 hp) (critical29 hp),by linarith⟩

#print axioms weighted_identity29
#print axioms all_gaps29
end
end LimitPath
