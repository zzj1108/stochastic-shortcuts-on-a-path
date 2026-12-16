import SlideOOL20
import SlideOOR20
set_option autoImplicit false
set_option maxHeartbeats 36000000
set_option maxRecDepth 8192
namespace LimitPath
noncomputable section
variable {a b c d s t p : ℝ}
theorem adjustOO20 (hp : prob16 p) (h : range20 a b c d s t)
    {e : ℝ} (hw : Near20 (layout16 a b c d (a-s) (d+t)) p e) :
    s+t≤200*e := by
  have left:=SlideOOL20.slide hp h
  have right:=SlideOOR20.slide hp h
  have v : shortLeft (a - 72*s/125 + 13*t/500) (b + 159*s/1000 + 17*t/125) (c - 12*s/125 + 9*t/200) (d - 11*s/500 + 259*t/500) := by
    simp only [range20,region20,near20,abs_le] at h
    unfold shortLeft Ordered4
    repeat' first | constructor | linarith only [h]
  apply comparison20 h (a-s) (d+t) _ _ _ _ hp v _ _ _ hw
  · linarith only [left,right]
  · rw [show a-s-a=-s by ring,abs_neg,abs_of_nonneg h.2.1]
  · rw [show d+t-d=t by ring,abs_of_nonneg h.2.2.2.1]

end
end LimitPath
