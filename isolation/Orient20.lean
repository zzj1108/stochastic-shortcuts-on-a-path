import LinkABC20
import LinkACB20
import LinkBAC20
import LinkBCA20
import LinkCAB20
import LinkCBA20
import Bank19
set_option autoImplicit false
set_option maxHeartbeats 18000000
set_option maxRecDepth 8192
namespace LimitPath
noncomputable section
namespace Audit18
variable {i j k x y z : Fin 3} {w : Trio}
variable {p : ℝ}
theorem oriented20 (hp : prob16 p) (hw : Admiss20 w p) (a : Order3 i j k) (b : Order3 x y z)
 (o : Sorted (w i).1 (w j).1 (w k).1 (w x).2 (w y).2 (w z).2) : Inside20 w := by
 have cases6 := orders _ _ _ _ _ _ a b
 rcases cases6 with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
 · exact CaseABC.locate20 hp hw a o rfl rfl rfl
 · exact CaseACB.locate20 hp hw a o rfl rfl rfl
 · exact CaseBAC.locate20 hp hw a o rfl rfl rfl
 · exact CaseBCA.locate20 hp hw a o rfl rfl rfl
 · exact CaseCAB.locate20 hp hw a o rfl rfl rfl
 · exact CaseCBA.locate20 hp hw a o rfl rfl rfl

theorem sublevel20 (hp : prob16 p) (hw : Admiss20 w p) : Inside20 w ∨ Inside20 (flipped w) := by
 have a : 0<p := by linarith [hp.1]
 have b : p≤2/5 := by linarith [hp.2]
 have he:=hw.2 _ last15.valid
 have exp : p*(1/5000000)≤expense17 p/20000 := by
   unfold expense17
   linarith only [mul_le_mul_of_nonneg_left (show (1-p)^2≥1/250 by nlinarith) a.le]
 obtain ⟨g,h⟩:=(shared17 hw.1 a b (he.trans (add_le_add le_rfl exp))).1
 obtain ⟨i,j,k,x,y,z,a,b,l,m,t,n,r⟩ := reduce17 (w:=w) (fun i j=>g.trans_le (h i j))
 have v:=hw.1
 have L := (valid_of_mem v i).1
 have R := (valid_of_mem v z).2.2
 rcases le_total ((w k).1-(w i).1) ((w z).2-(w x).2) with g|g
 · exact Or.inl (oriented20 hp hw a b ⟨L,l,m,by linarith only [t],n,r,R,g⟩)
 · right
   apply oriented20 (i:=z) (j:=y) (k:=x) (x:=k) (y:=j) (z:=i) (w:=flipped w)
     hp (flip20 hw) (by unfold Order3 at b ⊢; omega) (by unfold Order3 at a ⊢; omega)
   simp only [Sorted,flipped,flipEdge]
   repeat' first | constructor | linarith only [L,R,l,m,n,r,t,g]

#print axioms sublevel20
end Audit18
end
end LimitPath
