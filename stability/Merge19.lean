import AdjustII19
import AdjustIO19
import AdjustOI19
import AdjustOO19
import Orient19
set_option autoImplicit false
set_option maxHeartbeats 26000000
set_option maxRecDepth 8192
namespace LimitPath
noncomputable section

variable {a b c d x y p : ℝ} {w u : Trio}
theorem force19 (hp : prob16 p) (g : zone19 a b c d x y)
 (v : Best (layout16 a b c d x y) p) : x=a ∧ y=d := by
 obtain ⟨o,h,k⟩:=g
 have r : range19 a b c d |x-a| |y-d| := ⟨o,abs_nonneg _,h,abs_nonneg _,k⟩
 rcases le_total a x with hx|hx <;> rcases le_total d y with hy|hy
 · rw [abs_of_nonneg (sub_nonneg.mpr hx),abs_of_nonneg (sub_nonneg.mpr hy)] at r
   have e:=adjustIO19 hp r
   rw [show a+(x-a)=x by ring,show d+(y-d)=y by ring] at e
   exact e v
 · rw [abs_of_nonneg (sub_nonneg.mpr hx),abs_of_nonpos (sub_nonpos.mpr hy)] at r
   have e:=adjustII19 hp r
   rw [show a+(x-a)=x by ring,show d- -(y-d)=y by ring] at e
   exact e v
 · rw [abs_of_nonpos (sub_nonpos.mpr hx),abs_of_nonneg (sub_nonneg.mpr hy)] at r
   have e:=adjustOO19 hp r
   rw [show a- -(x-a)=x by ring,show d+(y-d)=y by ring] at e
   exact e v
 · rw [abs_of_nonpos (sub_nonpos.mpr hx),abs_of_nonpos (sub_nonpos.mpr hy)] at r
   have e:=adjustOI19 hp r
   rw [show a- -(x-a)=x by ring,show d- -(y-d)=y by ring] at e
   exact e v
theorem backward19 (v : Best w p) (m : Perm18 u w) : Best u p := by
 obtain ⟨σ,e⟩:=labels18.mp m
 apply permBest18 v
 apply labels18.mpr
 refine ⟨σ.symm,?_⟩
 rw [← e]
 funext i
 simp

theorem found19 (hp : prob16 p) (v : Best w p) (e : Inside19 w) :
 ∃ a b c d : ℝ, region19 a b c d ∧ Best (braid a b c d) p ∧ Perm18 (braid a b c d) w := by
 obtain ⟨i,j,k,o,a,b,c,d,x,y,z,h⟩:=e
 have g:=backward19 (u:=layout16 a b c d x y) v ⟨i,j,k,o,h⟩
 obtain ⟨hx,hy⟩:=force19 hp z g
 subst x
 subst y
 exact ⟨a,b,c,d,z.1,g,⟨i,j,k,o,h⟩⟩
theorem sites19 (hp : prob16 p) (v : Best w p) :
 ∃ a b c d : ℝ, region19 a b c d ∧ Best (braid a b c d) p ∧ Orbit18 (braid a b c d) w := by
 rcases Audit18.sublevel19 hp v with h|h
 · obtain ⟨a,b,c,d,g,q,e⟩:=found19 hp v h
   exact ⟨a,b,c,d,g,q,Or.inl e⟩
 · obtain ⟨a,b,c,d,g,q,e⟩:=found19 hp (flip_best v) h
   exact ⟨a,b,c,d,g,q,Or.inr e⟩
#print axioms force19
#print axioms sites19
end
end LimitPath
