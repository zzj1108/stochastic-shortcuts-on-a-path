import SlideIIR19
import Range20
set_option autoImplicit false
set_option maxHeartbeats 36000000
set_option maxRecDepth 8192
namespace LimitPath
noncomputable section
variable {a b c d s t p : ℝ}
namespace SlideIIR20
open SlideIIR19
theorem rate (hp : prob16 p) (h : range20 a b c d s t) :
    1/200≤mix19 p p (uS a b c d s t) (uT a b c d s t) (uU a b c d s t) := by
  obtain ⟨⟨ha,hb,hc,hd,_⟩,sl,sr,tl,tr⟩:=h
  unfold near20 at ha hb hc hd
  have hs : |s|≤56/10000 := by rwa [abs_of_nonneg sl]
  have ht : |t|≤56/10000 := by rwa [abs_of_nonneg tl]
  apply block19 hp
  · unfold mix19 uS uT uU
    linarith only [sq_nonneg (a-174771/1000000),
      (mulRad19 ha hb).2,
      (mulRad19 ha hc).2,
      (mulRad19 ha hd).2,
      (mulRad19 ha hs).2,
      (mulRad19 ha ht).1,
      (abs_le.mp ha).2,
      (mulRad19 hb hb).2,
      (mulRad19 hb hc).1,
      (mulRad19 hb hd).1,
      (mulRad19 hb hs).1,
      (mulRad19 hb ht).2,
      (abs_le.mp hb).2,
      (mulRad19 hc hc).2,
      (mulRad19 hc hd).2,
      (mulRad19 hc hs).2,
      (mulRad19 hc ht).1,
      (abs_le.mp hc).2,
      sq_nonneg (d-832689/1000000),
      (mulRad19 hd hs).2,
      (mulRad19 hd ht).1,
      (abs_le.mp hd).2,
      (mulRad19 hs hs).2,
      (mulRad19 hs ht).2,
      (abs_le.mp hs).2,
      (mulRad19 ht ht).2,
      tl]
  · unfold mix19 uS uT uU
    linarith only [sq_nonneg (a-174771/1000000),
      (mulRad19 ha hb).2,
      (mulRad19 ha hc).2,
      (mulRad19 ha hd).2,
      (mulRad19 ha hs).2,
      (mulRad19 ha ht).1,
      (abs_le.mp ha).2,
      (mulRad19 hb hb).2,
      (mulRad19 hb hc).1,
      (mulRad19 hb hd).1,
      (mulRad19 hb hs).1,
      (mulRad19 hb ht).2,
      (abs_le.mp hb).1,
      (mulRad19 hc hc).2,
      (mulRad19 hc hd).2,
      (mulRad19 hc hs).2,
      (mulRad19 hc ht).1,
      (abs_le.mp hc).2,
      sq_nonneg (d-832689/1000000),
      (mulRad19 hd hs).2,
      (mulRad19 hd ht).1,
      (abs_le.mp hd).2,
      (mulRad19 hs hs).2,
      (mulRad19 hs ht).2,
      (abs_le.mp hs).2,
      (mulRad19 ht ht).2,
      tl]
  · unfold mix19 uS uT uU
    linarith only [sq_nonneg (a-174771/1000000),
      (mulRad19 ha hb).2,
      (mulRad19 ha hc).2,
      (mulRad19 ha hd).2,
      (mulRad19 ha hs).2,
      (mulRad19 ha ht).1,
      (abs_le.mp ha).2,
      (mulRad19 hb hb).2,
      (mulRad19 hb hc).1,
      (mulRad19 hb hd).1,
      (mulRad19 hb hs).1,
      (mulRad19 hb ht).2,
      (abs_le.mp hb).1,
      sq_nonneg (c-681191/1000000),
      (mulRad19 hc hd).2,
      (mulRad19 hc hs).2,
      (mulRad19 hc ht).1,
      (abs_le.mp hc).1,
      sq_nonneg (d-832689/1000000),
      (mulRad19 hd hs).2,
      (mulRad19 hd ht).1,
      (abs_le.mp hd).1,
      (mulRad19 hs hs).2,
      (mulRad19 hs ht).2,
      (abs_le.mp hs).2,
      (mulRad19 ht ht).2,
      tl]
theorem slide (hp : prob16 p) (h : range20 a b c d s t) :
    q19 p (a + 517*s/1000 + 3*t/500) (b - 32*s/125 + 23*t/1000) (c - 33*s/1000 + 47*t/1000) (d - 21*s/1000 - 57*t/125)+t/200 ≤ q19 p (a + 517*s/1000) (b - 32*s/125) (c - 33*s/1000) (d - 21*s/1000) + panelGain16 p (1-d) (1-c) (1-b) (1-(a+s)) (1-a) (1-(d-t)) := by
  have nn : 0≤t:=h.2.2.2.1
  have m:=mul_le_mul_of_nonneg_left (SlideIIR20.rate hp h) nn
  rw [show 1-(d-t)=1-d+t by ring,factorIn16 _ _ _ _ _ _ nn]
  unfold q19 mix19 lineS twoPart16 lineU part gain tollIn SIn16 TIn16 UIn16
  unfold mix19 uS uT uU at m
  linarith only [m]
end SlideIIR20

end
end LimitPath
