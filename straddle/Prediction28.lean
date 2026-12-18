import Algebra28
set_option autoImplicit false
set_option maxHeartbeats 8000000
namespace LimitPath
noncomputable section
open Filter Topology
variable {a x y z p c : ℝ}


macro "poly_step28" : tactic => `(tactic|
  repeat' first
    | exact Reg28.coord0 | exact Reg28.coord1 | exact Reg28.coord2
    | exact Reg28.coord3 | exact Reg28.coord4
    | apply Reg28.const | apply Reg28.add | apply Reg28.sub | apply Reg28.mul
    | apply Reg28.sq | apply Reg28.neg | apply Reg28.divc)

theorem hA28 : Reg28 (apply5 hA) := by
  unfold apply5
  simp only [hA,sL,sR,mL,mR,qL,qR]
  poly_step28
theorem hX28 : Reg28 (apply5 hX) := by
  unfold apply5
  simp only [hX,sL,sR,mL,mR,qL,qR]
  poly_step28
theorem hY28 : Reg28 (apply5 hY) := by
  unfold apply5
  simp only [hY,sL,sR,mL,mR,qL,qR]
  poly_step28
theorem hZ28 : Reg28 (apply5 hZ) := by
  unfold apply5
  simp only [hZ,sL,sR,mL,mR,qL,qR]
  poly_step28

theorem correction28 : Reg28 (apply5 correction) := by
  change Reg28 (fun v=>sysA (apply5 hA v) (apply5 hX v) (apply5 hY v) (apply5 hZ v))
  unfold sysA
  exact Reg28.divc _ (((Reg28.const diag).mul hA28).add ((Reg28.const m2).mul
    ((hX28.add hY28).add hZ28))).neg

theorem leaf28 {F : Input5→ℝ} (g : Reg28 F) :
    Reg28 (fun v=>sysB (apply5 correction v) (F v)) :=
  Reg28.divc _ (((Reg28.const m2).mul correction28).sub g)

def OutPoly28 (u : ℝ → Output4) :=
  Poly28 (fun p=>(u p).1) ∧ Poly28 (fun p=>(u p).2.1) ∧
  Poly28 (fun p=>(u p).2.2.1) ∧ Poly28 (fun p=>(u p).2.2.2)

theorem step_poly28 {u : ℝ→Output4} (h0 : OutPoly28 u) :
    OutPoly28 (fun p=>map28 p (u p)) := by
  have e : InPoly28 (fun p=>lift28 p (u p)) :=
    ⟨Poly28.id,Poly28.id.mul h0.1,(Poly28.const (-V)).add (Poly28.id.mul h0.2.1),
      Poly28.id.mul h0.2.2.1,(Poly28.const V).add (Poly28.id.mul h0.2.2.2)⟩
  exact ⟨correction28.2.1 _ e,(leaf28 hX28).2.1 _ e,(leaf28 hY28).2.1 _ e,(leaf28 hZ28).2.1 _ e⟩

theorem difference28 : ∃ D : Arg28→Output4, Continuous D ∧
    ∀ (v w z : Input5) (t : ℝ), v=w+t • z → predicted v=predicted w+t • D (v,w,z) := by
  obtain ⟨a0,ca0,ea⟩:=correction28.2.2
  obtain ⟨x0,cx0,ex⟩:=(leaf28 hX28).2.2
  obtain ⟨y0,cy0,ey⟩:=(leaf28 hY28).2.2
  obtain ⟨z0,cz0,ez⟩:=(leaf28 hZ28).2.2
  refine ⟨fun b=>(a0 b,x0 b,y0 b,z0 b),by fun_prop,?_⟩
  intro v w z t h0
  exact Prod.ext (ea v w z t h0) (Prod.ext (ex v w z t h0)
    (Prod.ext (ey v w z t h0) (ez v w z t h0)))

#print axioms difference28
#print axioms step_poly28
end
end LimitPath
