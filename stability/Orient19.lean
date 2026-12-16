import LinkABC19
import LinkACB19
import LinkBAC19
import LinkBCA19
import LinkCAB19
import LinkCBA19
import Bank19
set_option autoImplicit false
set_option maxHeartbeats 18000000
set_option maxRecDepth 8192
namespace LimitPath
noncomputable section
namespace Audit18
variable {i j k x y z : Fin 3} {w : Trio}
variable {p : ℝ}
theorem oriented19 (hp : prob16 p) (hw : Best w p) (a : Order3 i j k) (b : Order3 x y z)
 (o : Sorted (w i).1 (w j).1 (w k).1 (w x).2 (w y).2 (w z).2) : Inside19 w := by
 have cases6 := orders _ _ _ _ _ _ a b
 rcases cases6 with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
 · exact CaseABC.locate19 hp hw a o rfl rfl rfl
 · exact CaseACB.locate19 hp hw a o rfl rfl rfl
 · exact CaseBAC.locate19 hp hw a o rfl rfl rfl
 · exact CaseBCA.locate19 hp hw a o rfl rfl rfl
 · exact CaseCAB.locate19 hp hw a o rfl rfl rfl
 · exact CaseCBA.locate19 hp hw a o rfl rfl rfl

theorem sublevel19 (hp : prob16 p) (hw : Best w p) : Inside19 w ∨ Inside19 (flipped w) := by
 obtain ⟨g,h⟩:=(optimal17 (by linarith [hp.1]) (by linarith [hp.2]) hw).1
 obtain ⟨i,j,k,x,y,z,a,b,l,m,t,n,r⟩ := reduce17 (w:=w) (fun i j=>g.trans_le (h i j))
 have v:=hw.1
 have L := (valid_of_mem v i).1
 have R := (valid_of_mem v z).2.2
 rcases le_total ((w k).1-(w i).1) ((w z).2-(w x).2) with g|g
 · exact Or.inl (oriented19 hp hw a b ⟨L,l,m,by linarith only [t],n,r,R,g⟩)
 · right
   apply oriented19 (i:=z) (j:=y) (k:=x) (x:=k) (y:=j) (z:=i) (w:=flipped w)
     hp (flip_best hw) (by unfold Order3 at b ⊢; omega) (by unfold Order3 at a ⊢; omega)
   simp only [Sorted,flipped,flipEdge]
   repeat' first | constructor | linarith only [L,R,l,m,n,r,t,g]

#print axioms sublevel19
end Audit18
end
end LimitPath
