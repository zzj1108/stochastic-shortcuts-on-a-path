import SlideOIL34
import SlideOIR34
set_option autoImplicit false
set_option maxHeartbeats 36000000
set_option maxRecDepth 8192
namespace LimitPath
noncomputable section
variable {a b c d s t p : ℝ}
theorem adjustOI34 (hp : prob16 p) (h : range34 a b c d s t)
    (hw : Robust34 (layout16 a b c d (a-s) (d-t)) p) :
    a-s=a ∧ d-t=d := by
  have left:=SlideOIL34.slide hp h
  have right:=SlideOIR34.slide hp h
  have v : shortLeft (a - 72*s/125 + 3*t/500) (b + 159*s/1000 + 23*t/1000) (c - 12*s/125 + 47*t/1000) (d - 11*s/500 - 57*t/125) := by
    simp only [range34,region34,near34,abs_le] at h
    unfold shortLeft Ordered4
    repeat' first | constructor | linarith only [h]
  apply comparison34 h (a-s) (d-t) _ _ _ _ hp v _ _ _ _ hw
  · linarith only [left,right]
  · rw [show a-s-a=-s by ring,abs_neg,abs_of_nonneg h.2.1]
  · rw [show d-t-d=-t by ring,abs_neg,abs_of_nonneg h.2.2.2.1]
  · intro i
    obtain ⟨_,sl,_,tl,_⟩:=h
    rcases cover3 0 1 2 i (by unfold Order3;decide) with rfl|rfl|rfl <;>
      simp only [layout16,braid0,braid1,braid2,abs_le,if_true,if_false,show (1 : Fin 3) ≠ 0 by decide,show (2 : Fin 3) ≠ 0 by decide,show (2 : Fin 3) ≠ 1 by decide, ↓reduceIte] <;>
      repeat' first | constructor | linarith only [sl,tl]

end
end LimitPath
