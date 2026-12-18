import Range34
set_option autoImplicit false
set_option maxHeartbeats 36000000
set_option maxRecDepth 8192
namespace LimitPath
noncomputable section
variable {a b c d s t p : ℝ}
namespace SlideOOR34
def uS (a b c d s t : ℝ) := (-3153000000*a^2 - 342000000*a*c + 9144000000*a*d - 6508080000*a*s + 6850623000*a*t - 7116000000*a + 6702000000*b^2 - 6876000000*b*d + 2282508000*b*s - 869412000*b*t + 1320000000*b - 909000000*c^2 + 371520000*c*s - 45351000*c*t + 852000000*c - 1998000000*d^2 + 4755684000*d*s + 5612340000*d*t + 2376000000*d + 1985640942*s^2 + 1310686860*s*t - 3001368000*s + 3320342497*t^2 - 2104194000*t)/12000000000
def uT (a b c d s t : ℝ) := (-16941000000*a^2 + 7554000000*a*b + 3042000000*a*c + 16614000000*a*d + 29173578000*a*s + 7870677000*a*t - 9756000000*a - 8961000000*b^2 - 2406000000*b*c + 25830000000*b*d - 1603986000*b*s + 15601341000*b*t - 13716000000*b - 474000000*c^2 + 312000000*c*d - 3382602000*c*s + 4678416000*c*t + 216000000*c - 9354000000*d^2 - 16685070000*d*s + 2015070000*d*t + 8040000000*d - 12740606685*s^2 - 7553356209*s*t + 8820996000*s + 7710584986*t^2 - 6622296000*t)/12000000000
def uU (a b c d s t : ℝ) := (1614000000*a^2 - 1980000000*a*b - 2174148000*a*s - 92676000*a*t + 696000000*a + 171000000*b^2 + 1638000000*b*c + 1037610000*b*s + 34371000*b*t - 2412000000*b + 3438000000*c^2 - 8514000000*c*d - 212346000*c*s - 1939032000*c*t + 6768000000*c + 15825000000*d^2 + 1177044000*d*s + 19573785000*d*t - 17244000000*d + 705889743*s^2 + 342370167*s*t - 1582764000*s + 4207409690*t^2 - 4252884000*t)/12000000000
theorem rate (hp : prob16 p) (h : range34 a b c d s t) :
    1/1000≤mix19 p p (uS a b c d s t) (uT a b c d s t) (uU a b c d s t) := by
  obtain ⟨⟨ha,hb,hc,hd,_⟩,sl,sr,tl,tr⟩:=h
  unfold near34 at ha hb hc hd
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
theorem slide (hp : prob16 p) (h : range34 a b c d s t) :
    q19 p (a - 72*s/125 + 13*t/500) (b + 159*s/1000 + 17*t/125) (c - 12*s/125 + 9*t/200) (d - 11*s/500 + 259*t/500)+t/1000 ≤ q19 p (a - 72*s/125) (b + 159*s/1000) (c - 12*s/125) (d - 11*s/500) + panelGain16 p (1-d) (1-c) (1-b) (1-(a-s)) (1-a) (1-(d+t)) := by
  have nn : 0≤t:=h.2.2.2.1
  have m:=mul_le_mul_of_nonneg_left (rate hp h) nn
  rw [show 1-(d+t)=1-d-t by ring,factorOut16 _ _ _ _ _ _ nn]
  unfold q19 mix19 lineS twoPart16 lineU part gain tollIn SOut16 TOut16 UOut16
  unfold mix19 uS uT uU at m
  linarith only [m]
end SlideOOR34

end
end LimitPath
