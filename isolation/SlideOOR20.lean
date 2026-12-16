import SlideOOR19
import Range20
set_option autoImplicit false
set_option maxHeartbeats 36000000
set_option maxRecDepth 8192
namespace LimitPath
noncomputable section
variable {a b c d s t p : ℝ}
namespace SlideOOR20
open SlideOOR19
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
      (mulRad19 ha hc).1,
      (mulRad19 ha hd).1,
      (mulRad19 ha hs).1,
      (mulRad19 ha ht).1,
      (abs_le.mp ha).2,
      sq_nonneg (b-281289/1000000),
      (mulRad19 hb hc).2,
      (mulRad19 hb hd).1,
      (mulRad19 hb hs).1,
      (mulRad19 hb ht).1,
      (abs_le.mp hb).2,
      (mulRad19 hc hc).2,
      (mulRad19 hc hd).2,
      (mulRad19 hc hs).2,
      (mulRad19 hc ht).1,
      (abs_le.mp hc).2,
      (mulRad19 hd hd).2,
      (mulRad19 hd hs).2,
      (mulRad19 hd ht).1,
      (abs_le.mp hd).2,
      (mulRad19 hs hs).2,
      (mulRad19 hs ht).2,
      (abs_le.mp hs).2,
      sq_nonneg (t),
      tl]
  · unfold mix19 uS uT uU
    linarith only [(mulRad19 ha ha).2,
      (mulRad19 ha hb).1,
      (mulRad19 ha hc).1,
      (mulRad19 ha hd).1,
      (mulRad19 ha hs).1,
      (mulRad19 ha ht).1,
      (abs_le.mp ha).1,
      sq_nonneg (b-281289/1000000),
      (mulRad19 hb hc).2,
      (mulRad19 hb hd).1,
      (mulRad19 hb hs).1,
      (mulRad19 hb ht).1,
      (abs_le.mp hb).1,
      (mulRad19 hc hc).2,
      (mulRad19 hc hd).2,
      (mulRad19 hc hs).2,
      (mulRad19 hc ht).1,
      (abs_le.mp hc).2,
      (mulRad19 hd hd).2,
      (mulRad19 hd hs).2,
      (mulRad19 hd ht).1,
      (abs_le.mp hd).1,
      (mulRad19 hs hs).2,
      (mulRad19 hs ht).2,
      (abs_le.mp hs).2,
      sq_nonneg (t),
      tl]
  · unfold mix19 uS uT uU
    linarith only [(mulRad19 ha ha).2,
      (mulRad19 ha hb).1,
      (mulRad19 ha hc).1,
      (mulRad19 ha hd).1,
      (mulRad19 ha hs).1,
      (mulRad19 ha ht).1,
      (abs_le.mp ha).1,
      sq_nonneg (b-281289/1000000),
      (mulRad19 hb hc).2,
      (mulRad19 hb hd).1,
      (mulRad19 hb hs).1,
      (mulRad19 hb ht).1,
      (abs_le.mp hb).1,
      (mulRad19 hc hc).2,
      (mulRad19 hc hd).2,
      (mulRad19 hc hs).2,
      (mulRad19 hc ht).1,
      (abs_le.mp hc).1,
      (mulRad19 hd hd).2,
      (mulRad19 hd hs).2,
      (mulRad19 hd ht).1,
      (abs_le.mp hd).1,
      (mulRad19 hs hs).2,
      (mulRad19 hs ht).2,
      (abs_le.mp hs).2,
      sq_nonneg (t),
      tl]
theorem slide (hp : prob16 p) (h : range20 a b c d s t) :
    q19 p (a - 72*s/125 + 13*t/500) (b + 159*s/1000 + 17*t/125) (c - 12*s/125 + 9*t/200) (d - 11*s/500 + 259*t/500)+t/200 ≤ q19 p (a - 72*s/125) (b + 159*s/1000) (c - 12*s/125) (d - 11*s/500) + panelGain16 p (1-d) (1-c) (1-b) (1-(a-s)) (1-a) (1-(d+t)) := by
  have nn : 0≤t:=h.2.2.2.1
  have m:=mul_le_mul_of_nonneg_left (SlideOOR20.rate hp h) nn
  rw [show 1-(d+t)=1-d-t by ring,factorOut16 _ _ _ _ _ _ nn]
  unfold q19 mix19 lineS twoPart16 lineU part gain tollIn SOut16 TOut16 UOut16
  unfold mix19 uS uT uU at m
  linarith only [m]
end SlideOOR20

end
end LimitPath
