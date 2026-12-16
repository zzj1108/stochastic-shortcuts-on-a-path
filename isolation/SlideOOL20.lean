import SlideOOL19
import Range20
set_option autoImplicit false
set_option maxHeartbeats 36000000
set_option maxRecDepth 8192
namespace LimitPath
noncomputable section
variable {a b c d s t p : ℝ}
namespace SlideOOL20
open SlideOOL19
theorem rate (hp : prob16 p) (h : range20 a b c d s t) :
    1/200≤mix19 p p (uS a b c d s t) (uT a b c d s t) (uU a b c d s t) := by
  obtain ⟨⟨ha,hb,hc,hd,_⟩,sl,sr,tl,tr⟩:=h
  unfold near20 at ha hb hc hd
  have hs : |s|≤56/10000 := by rwa [abs_of_nonneg sl]
  have ht : |t|≤56/10000 := by rwa [abs_of_nonneg tl]
  apply block19 hp
  · unfold mix19 uS uT uU
    linarith only [(mulRad19 ha ha).2,
      (mulRad19 ha hb).1,
      (mulRad19 ha hc).2,
      (mulRad19 ha hd).1,
      (mulRad19 ha hs).2,
      (mulRad19 ha ht).1,
      (abs_le.mp ha).1,
      (mulRad19 hb hb).2,
      (mulRad19 hb hc).2,
      (mulRad19 hb hd).1,
      (mulRad19 hb hs).2,
      (abs_le.mp hb).2,
      sq_nonneg (c-681191/1000000),
      (mulRad19 hc hd).2,
      (mulRad19 hc hs).2,
      (mulRad19 hc ht).2,
      (abs_le.mp hc).2,
      (mulRad19 hd hd).2,
      (mulRad19 hd hs).2,
      (mulRad19 hd ht).2,
      (abs_le.mp hd).1,
      sq_nonneg (s),
      (mulRad19 hs ht).2,
      sl,
      (mulRad19 ht ht).2,
      (abs_le.mp ht).2]
  · unfold mix19 uS uT uU
    linarith only [(mulRad19 ha ha).2,
      (mulRad19 ha hb).1,
      (mulRad19 ha hc).2,
      (mulRad19 ha hd).1,
      (mulRad19 ha hs).2,
      (mulRad19 ha ht).1,
      (abs_le.mp ha).2,
      (mulRad19 hb hb).2,
      (mulRad19 hb hc).2,
      (mulRad19 hb hd).1,
      (mulRad19 hb hs).2,
      (abs_le.mp hb).1,
      sq_nonneg (c-681191/1000000),
      (mulRad19 hc hd).2,
      (mulRad19 hc hs).2,
      (mulRad19 hc ht).2,
      (abs_le.mp hc).1,
      (mulRad19 hd hd).2,
      (mulRad19 hd hs).2,
      (mulRad19 hd ht).2,
      (abs_le.mp hd).1,
      sq_nonneg (s),
      (mulRad19 hs ht).2,
      sl,
      (mulRad19 ht ht).2,
      (abs_le.mp ht).2]
  · unfold mix19 uS uT uU
    linarith only [(mulRad19 ha ha).2,
      (mulRad19 ha hb).1,
      (mulRad19 ha hc).2,
      (mulRad19 ha hd).1,
      (mulRad19 ha hs).2,
      (mulRad19 ha ht).1,
      (abs_le.mp ha).2,
      (mulRad19 hb hb).2,
      (mulRad19 hb hc).2,
      (mulRad19 hb hd).1,
      (mulRad19 hb hs).2,
      (abs_le.mp hb).1,
      sq_nonneg (c-681191/1000000),
      (mulRad19 hc hd).2,
      (mulRad19 hc hs).2,
      (mulRad19 hc ht).2,
      (abs_le.mp hc).1,
      (mulRad19 hd hd).2,
      (mulRad19 hd hs).2,
      (mulRad19 hd ht).2,
      (abs_le.mp hd).2,
      sq_nonneg (s),
      (mulRad19 hs ht).2,
      sl,
      (mulRad19 ht ht).2,
      (abs_le.mp ht).2]
theorem slide (hp : prob16 p) (h : range20 a b c d s t) :
    q19 p (a - 72*s/125) (b + 159*s/1000) (c - 12*s/125) (d - 11*s/500)+s/200 ≤ q19 p a b c d + panelGain16 p a b c (d+t) (d+t) (a-s) := by
  have nn : 0≤s:=h.2.1
  have m:=mul_le_mul_of_nonneg_left (SlideOOL20.rate hp h) nn
  rw [factorOut16 _ _ _ _ _ _ nn]
  unfold q19 mix19 lineS twoPart16 lineU part gain tollIn SOut16 TOut16 UOut16
  unfold mix19 uS uT uU at m
  linarith only [m]
end SlideOOL20

end
end LimitPath
