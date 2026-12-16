import SlideIOL19
import SlideIOR19
set_option autoImplicit false
set_option maxHeartbeats 36000000
set_option maxRecDepth 8192
namespace LimitPath
noncomputable section
variable {a b c d s t p : ℝ}
theorem adjustIO19 (hp : prob16 p) (h : range19 a b c d s t)
    (hw : Best (layout16 a b c d (a+s) (d+t)) p) :
    a+s=a ∧ d+t=d := by
  have left:=SlideIOL19.slide hp h
  have right:=SlideIOR19.slide hp h
  have v : shortLeft (a + 517*s/1000 + 13*t/500) (b - 32*s/125 + 17*t/125) (c - 33*s/1000 + 9*t/200) (d - 21*s/1000 + 259*t/500) := by
    simp only [range19,region19,near19,abs_le] at h
    unfold shortLeft Ordered4
    repeat' first | constructor | linarith only [h]
  apply comparison19 h (a+s) (d+t) _ _ _ _ hp v _ _ _ hw
  · linarith only [left,right]
  · rw [show a+s-a=s by ring,abs_of_nonneg h.2.1]
  · rw [show d+t-d=t by ring,abs_of_nonneg h.2.2.2.1]

end
end LimitPath
