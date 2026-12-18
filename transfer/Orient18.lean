import LinkABC18
import LinkACB18
import LinkBAC18
import LinkBCA18
import LinkCAB18
import LinkCBA18
import CoreMain
set_option autoImplicit false
set_option maxHeartbeats 18000000
set_option maxRecDepth 8192
namespace LimitPath
noncomputable section
namespace Audit18
variable {i j k x y z : Fin 3} {w : Trio}
theorem orders : ∀ i j k x y z : Fin 3, Order3 i j k → Order3 x y z →
   (x=i ∧ y=j ∧ z=k) ∨
   (x=i ∧ y=k ∧ z=j) ∨
   (x=j ∧ y=i ∧ z=k) ∨
   (x=j ∧ y=k ∧ z=i) ∨
   (x=k ∧ y=i ∧ z=j) ∨
   (x=k ∧ y=j ∧ z=i) := by
  unfold Order3
  decide +kernel
theorem oriented (q : energy w (1/4)≤cutoff) (a : Order3 i j k) (b : Order3 x y z)
 (o : Sorted (w i).1 (w j).1 (w k).1 (w x).2 (w y).2 (w z).2) : Inside w := by
 have cases6 := orders _ _ _ _ _ _ a b
 rcases cases6 with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
 · exact CaseABC.locate q a o rfl rfl rfl
 · exact CaseACB.locate q a o rfl rfl rfl
 · exact CaseBAC.locate q a o rfl rfl rfl
 · exact CaseBCA.locate q a o rfl rfl rfl
 · exact CaseCAB.locate q a o rfl rfl rfl
 · exact CaseCBA.locate q a o rfl rfl rfl

theorem sublevel (v : w∈box 3) (q : energy w (1/4)≤cutoff) : Inside w ∨ Inside (flipped w) := by
 have h : energy w (1/4) ≤ energy last15.plan (1/4)+expense17 (1/4)/20000 := by
   have g : cutoff ≤ number16+1/10^14+expense17 (1/4)/20000 := by
     norm_num [cutoff,number16,expense17]
   exact q.trans (g.trans (add_le_add value16.2.le le_rfl))
 obtain ⟨i,j,k,x,y,z,a,b,l,m,t,n,r⟩ :=
   (active17 v (by norm_num) (by norm_num) h).2 le_rfl |>.1
 have L := (valid_of_mem v i).1
 have R := (valid_of_mem v z).2.2
 rcases le_total ((w k).1-(w i).1) ((w z).2-(w x).2) with g|g
 · exact Or.inl (oriented q a b ⟨L,l,m,by linarith only [t],n,r,R,g⟩)
 · right
   apply oriented (i:=z) (j:=y) (k:=x) (x:=k) (y:=j) (z:=i) (w:=flipped w)
     (by rw [flip_energy]; exact q) (by unfold Order3 at b ⊢; omega) (by unfold Order3 at a ⊢; omega)
   simp only [Sorted,flipped,flipEdge]
   repeat' first | constructor | linarith only [L,R,l,m,n,r,t,g]

#print axioms sublevel
end Audit18
end
end LimitPath
