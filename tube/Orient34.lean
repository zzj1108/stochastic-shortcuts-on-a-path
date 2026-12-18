import LinkABC34
import LinkACB34
import LinkBAC34
import LinkBCA34
import LinkCAB34
import LinkCBA34
import Bank19
set_option autoImplicit false
set_option maxHeartbeats 18000000
set_option maxRecDepth 8192
namespace LimitPath
noncomputable section
namespace Audit18
variable {i j k x y z : Fin 3} {w : Trio}
variable {p : ℝ}
theorem oriented34 (hp : prob16 p) (hw : Tube34.Almost w p) (a : Order3 i j k) (b : Order3 x y z)
 (o : Sorted (w i).1 (w j).1 (w k).1 (w x).2 (w y).2 (w z).2) : Inside34 w := by
 have cases6 := orders _ _ _ _ _ _ a b
 rcases cases6 with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
 · exact CaseABC.locate34 hp hw a o rfl rfl rfl
 · exact CaseACB.locate34 hp hw a o rfl rfl rfl
 · exact CaseBAC.locate34 hp hw a o rfl rfl rfl
 · exact CaseBCA.locate34 hp hw a o rfl rfl rfl
 · exact CaseCAB.locate34 hp hw a o rfl rfl rfl
 · exact CaseCBA.locate34 hp hw a o rfl rfl rfl

theorem sublevel34 (hp : prob16 p) (hw : Tube34.Almost w p) : Inside34 w ∨ Inside34 (flipped w) := by
 obtain ⟨g,h⟩:=hw.shared hp
 obtain ⟨i,j,k,x,y,z,a,b,l,m,t,n,r⟩ := reduce17 (w:=w) (fun i j=>g.trans_le (h i j))
 have v:=hw.1
 have L := (valid_of_mem v i).1
 have R := (valid_of_mem v z).2.2
 rcases le_total ((w k).1-(w i).1) ((w z).2-(w x).2) with g|g
 · exact Or.inl (oriented34 hp hw a b ⟨L,l,m,by linarith only [t],n,r,R,g⟩)
 · right
   apply oriented34 (i:=z) (j:=y) (k:=x) (x:=k) (y:=j) (z:=i) (w:=flipped w)
     hp (hw.flip) (by unfold Order3 at b ⊢; omega) (by unfold Order3 at a ⊢; omega)
   simp only [Sorted,flipped,flipEdge]
   repeat' first | constructor | linarith only [L,R,l,m,n,r,t,g]

#print axioms sublevel34
end Audit18
end
end LimitPath
