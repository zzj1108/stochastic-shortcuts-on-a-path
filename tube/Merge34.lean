import AdjustII34
import AdjustIO34
import AdjustOI34
import AdjustOO34
import Orient34
set_option autoImplicit false
set_option maxHeartbeats 26000000
set_option maxRecDepth 8342
namespace LimitPath
noncomputable section

variable {a b c d x y p : ℝ} {w u : Trio}
theorem force34 (hp : prob16 p) (g : zone34 a b c d x y)
 (v : Robust34 (layout16 a b c d x y) p) : x=a ∧ y=d := by
 obtain ⟨o,h,k⟩:=g
 have r : range34 a b c d |x-a| |y-d| := ⟨o,abs_nonneg _,h,abs_nonneg _,k⟩
 rcases le_total a x with hx|hx <;> rcases le_total d y with hy|hy
 · rw [abs_of_nonneg (sub_nonneg.mpr hx),abs_of_nonneg (sub_nonneg.mpr hy)] at r
   have e:=adjustIO34 hp r
   rw [show a+(x-a)=x by ring,show d+(y-d)=y by ring] at e
   exact e v
 · rw [abs_of_nonneg (sub_nonneg.mpr hx),abs_of_nonpos (sub_nonpos.mpr hy)] at r
   have e:=adjustII34 hp r
   rw [show a+(x-a)=x by ring,show d- -(y-d)=y by ring] at e
   exact e v
 · rw [abs_of_nonpos (sub_nonpos.mpr hx),abs_of_nonneg (sub_nonneg.mpr hy)] at r
   have e:=adjustOO34 hp r
   rw [show a- -(x-a)=x by ring,show d+(y-d)=y by ring] at e
   exact e v
 · rw [abs_of_nonpos (sub_nonpos.mpr hx),abs_of_nonpos (sub_nonpos.mpr hy)] at r
   have e:=adjustOI34 hp r
   rw [show a- -(x-a)=x by ring,show d- -(y-d)=y by ring] at e
   exact e v

open Tube34 Split33
theorem locate34 {q : Rate} (h : Around q p) (v : Win w q) :
 ∃ a b c d x y : ℝ, zone34 a b c d x y ∧ Orbit18 (layout16 a b c d x y) w := by
 rcases Audit18.sublevel34 h.1 (almost h v) with e|e
 · obtain ⟨i,j,k,o,a,b,c,d,x,y,z,f⟩:=e
   exact ⟨a,b,c,d,x,y,z,Or.inl ⟨i,j,k,o,f⟩⟩
 · obtain ⟨i,j,k,o,a,b,c,d,x,y,z,f⟩:=e
   exact ⟨a,b,c,d,x,y,z,Or.inr ⟨i,j,k,o,f⟩⟩

theorem collapse34 {q : Rate} (h : Tube q) (v : Win w q) :
 ∃ X : Site, ∃ t : Bool × Label18, region34 (X 0) (X 1) (X 2) (X 3) ∧
 rep18 (wire X) t=w ∧ Win (wire X) (q ∘ t.2.symm) := by
 obtain ⟨r,g⟩:=h
 obtain ⟨a,b,c,d,x,y,z,m⟩:=locate34 g v
 obtain ⟨t,e⟩:=extract_rep m
 have j:=(win_rep t).mp (e.symm ▸ v : Win (rep18 (layout16 a b c d x y) t) q)
 have k:Around (q ∘ t.2.symm) r:=⟨g.1,fun i=>g.2 (t.2.symm i)⟩
 obtain ⟨rfl,rfl⟩:=force34 g.1 z (robust34 k j)
 exact ⟨site x b c y,t,z.1,e,j⟩

#print axioms force34
#print axioms collapse34
end
end LimitPath
