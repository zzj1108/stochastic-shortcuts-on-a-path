import Leaves30
set_option autoImplicit false
set_option maxHeartbeats 8000000
namespace LimitPath
noncomputable section
open Filter Topology

open Set

def lower30 : Output4 := (18/100,64/100,76/100,82/100)
def upper30 : Output4 := (22/100,76/100,82/100,90/100)
def objective30 (p : ℝ) (u : Output4) := orderedCost p u.1 u.2.1 u.2.2.1 u.2.2.2

theorem band_solution30 {p : ℝ} (hp : Band30 p) :
    ∃ a x y z : ℝ, Region30 a x y z ∧ Interior a x y z ∧ Critical p a x y z := by
  have c : Continuous (objective30 p) := by unfold objective30 orderedCost part gain;fun_prop
  have b : (Icc lower30 upper30).Nonempty := by
    refine nonempty_Icc.mpr ?_
    exact ⟨by norm_num [lower30,upper30],by norm_num [lower30,upper30],
      by norm_num [lower30,upper30],by norm_num [lower30,upper30]⟩
  obtain ⟨⟨a,x,y,z⟩,⟨⟨a0,x0,y0,z0⟩,a1,x1,y1,z1⟩,h⟩ :=
    isCompact_Icc.exists_isMinOn b c.continuousOn
  change 18/100≤a at a0
  change 64/100≤x at x0
  change 76/100≤y at y0
  change 82/100≤z at z0
  change a≤22/100 at a1
  change x≤76/100 at x1
  change y≤82/100 at y1
  change z≤90/100 at z1
  have ma : IsMinOn (fun s=>orderedCost p s x y z) (Icc (18/100) (22/100)) a := by
    intro s m
    exact @h (s,x,y,z) ⟨⟨m.1,x0,y0,z0⟩,m.2,x1,y1,z1⟩
  have da : HasDerivAt (fun s=>orderedCost p s x y z) (ga p a x y z) a := by
    simpa using along30 p (hasDerivAt_id' a) (hasDerivAt_const a x) (hasDerivAt_const a y) (hasDerivAt_const a z)
  have fa:=faceA30 hp x0 x1 y0 y1 z0 z1
  obtain ⟨⟨al,ar⟩,ea⟩:=face_min30 ⟨a0,a1⟩ (by norm_num) ma da
    (fun e=>by rw [e];exact fa.1) (fun e=>by rw [e];exact fa.2)
  have mx : IsMinOn (fun s=>orderedCost p a s y z) (Icc (64/100) (76/100)) x := by
    intro s m
    exact @h (a,s,y,z) ⟨⟨a0,m.1,y0,z0⟩,a1,m.2,y1,z1⟩
  have dx : HasDerivAt (fun s=>orderedCost p a s y z) (gx p a x y z) x := by
    simpa using along30 p (hasDerivAt_const x a) (hasDerivAt_id' x) (hasDerivAt_const x y) (hasDerivAt_const x z)
  have fx:=faceX30 hp a0 a1 y0 y1 z0 z1
  obtain ⟨⟨xl,xr⟩,ex⟩:=face_min30 ⟨x0,x1⟩ (by norm_num) mx dx
    (fun e=>by rw [e];exact fx.1) (fun e=>by rw [e];exact fx.2)
  have my : IsMinOn (fun s=>orderedCost p a x s z) (Icc (76/100) (82/100)) y := by
    intro s m
    exact @h (a,x,s,z) ⟨⟨a0,x0,m.1,z0⟩,a1,x1,m.2,z1⟩
  have dy : HasDerivAt (fun s=>orderedCost p a x s z) (gy p a x y z) y := by
    simpa using along30 p (hasDerivAt_const y a) (hasDerivAt_const y x) (hasDerivAt_id' y) (hasDerivAt_const y z)
  have fy:=faceY30 hp a0 a1 x0 x1 z0 z1
  obtain ⟨⟨yl,yr⟩,ey⟩:=face_min30 ⟨y0,y1⟩ (by norm_num) my dy
    (fun e=>by rw [e];exact fy.1) (fun e=>by rw [e];exact fy.2)
  have mz : IsMinOn (fun s=>orderedCost p a x y s) (Icc (82/100) (90/100)) z := by
    intro s m
    exact @h (a,x,y,s) ⟨⟨a0,x0,y0,m.1⟩,a1,x1,y1,m.2⟩
  have dz : HasDerivAt (fun s=>orderedCost p a x y s) (gz p a x y z) z := by
    simpa using along30 p (hasDerivAt_const z a) (hasDerivAt_const z x) (hasDerivAt_const z y) (hasDerivAt_id' z)
  have fz:=faceZ30 hp a0 a1 x0 x1 y0 y1
  obtain ⟨⟨zl,zr⟩,ez⟩:=face_min30 ⟨z0,z1⟩ (by norm_num) mz dz
    (fun e=>by rw [e];exact fz.1) (fun e=>by rw [e];exact fz.2)
  refine ⟨a,x,y,z,?_,?_,ea,ex,ey,ez⟩
  · unfold Region30
    exact ⟨a0,by linarith,x0,by linarith,y0,y1,by linarith,by linarith⟩
  · unfold Interior
    exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith⟩

#print axioms band_solution30
end
end LimitPath
