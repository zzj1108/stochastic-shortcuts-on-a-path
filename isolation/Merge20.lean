import AdjustII20
import AdjustIO20
import AdjustOI20
import AdjustOO20
import Orient20
set_option autoImplicit false
set_option maxHeartbeats 26000000
set_option maxRecDepth 8192
namespace LimitPath
noncomputable section

variable {a b c d x y p : ℝ} {w u : Trio}
theorem force20 (hp : prob16 p) (g : zone20 a b c d x y)
 {e : ℝ} (v : Near20 (layout16 a b c d x y) p e) : |x-a|+|y-d|≤200*e := by
 obtain ⟨o,h,k⟩:=g
 have r : range20 a b c d |x-a| |y-d| := ⟨o,abs_nonneg _,h,abs_nonneg _,k⟩
 rcases le_total a x with hx|hx <;> rcases le_total d y with hy|hy
 · rw [abs_of_nonneg (sub_nonneg.mpr hx),abs_of_nonneg (sub_nonneg.mpr hy)] at r ⊢
   have e:=adjustIO20 hp r (e:=e)
   rw [show a+(x-a)=x by ring,show d+(y-d)=y by ring] at e
   exact e v
 · rw [abs_of_nonneg (sub_nonneg.mpr hx),abs_of_nonpos (sub_nonpos.mpr hy)] at r ⊢
   have e:=adjustII20 hp r (e:=e)
   rw [show a+(x-a)=x by ring,show d- -(y-d)=y by ring] at e
   exact e v
 · rw [abs_of_nonpos (sub_nonpos.mpr hx),abs_of_nonneg (sub_nonneg.mpr hy)] at r ⊢
   have e:=adjustOO20 hp r (e:=e)
   rw [show a- -(x-a)=x by ring,show d+(y-d)=y by ring] at e
   exact e v
 · rw [abs_of_nonpos (sub_nonpos.mpr hx),abs_of_nonpos (sub_nonpos.mpr hy)] at r ⊢
   have e:=adjustOI20 hp r (e:=e)
   rw [show a- -(x-a)=x by ring,show d- -(y-d)=y by ring] at e
   exact e v
#print axioms force20
end
end LimitPath
