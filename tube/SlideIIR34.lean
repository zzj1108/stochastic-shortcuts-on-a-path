import Range34
set_option autoImplicit false
set_option maxHeartbeats 36000000
set_option maxRecDepth 8192
namespace LimitPath
noncomputable section
variable {a b c d s t p : ℝ}
namespace SlideIIR34
def uS (a b c d s t : ℝ) := (5499000000*a^2 - 738000000*a*c - 9684000000*a*d - 3770316000*a*s + 7065603000*a*t + 6660000000*a - 3759000000*b^2 + 8622000000*b*d + 1743546000*b*s - 2052273000*b*t - 6300000000*b - 759000000*c^2 - 331452000*c*s - 37887000*c*t + 636000000*c - 1581000000*d^2 + 1528542000*d*s + 9005037000*d*t + 1404000000*d - 1208381307*s^2 - 347556867*s*t - 946452000*s - 4108962074*t^2 - 3657636000*t)/12000000000
def uT (a b c d s t : ℝ) := (-1719000000*a^2 - 1314000000*a*b - 3900000000*a*c - 3276000000*a*d - 8653566000*a*s - 5121147000*a*t + 6252000000*a - 108000000*b^2 + 2628000000*b*c - 11898000000*b*d + 3721092000*b*s + 2945076000*b*t + 12144000000*b + 633000000*c^2 + 6000000*c*d - 2514972000*c*s + 4519905000*c*t - 852000000*c + 4620000000*d^2 - 8934042000*d*s + 6503766000*d*t - 3216000000*d - 6282942108*s^2 - 3756308406*s*t + 9735072000*s + 5216576035*t^2 - 8848362000*t)/12000000000
def uU (a b c d s t : ℝ) := (99000000*a^2 - 102000000*a*b + 128478000*a*s - 579000*a*t + 20000000*a + 123000000*b^2 - 144000000*b*c - 110958000*b*s - 861000*b*t + 28000000*b + 1563000000*c^2 - 2982000000*c*d + 68328000*c*s + 2242701000*c*t + 1892000000*c + 5139000000*d^2 - 189432000*d*s - 3904461000*d*t - 5636000000*d + 48275811*s^2 + 43905621*s*t + 107092000*s + 125605962*t^2 + 4323852000*t)/4000000000
theorem rate (hp : prob16 p) (h : range34 a b c d s t) :
    1/1000≤mix19 p p (uS a b c d s t) (uT a b c d s t) (uU a b c d s t) := by
  obtain ⟨⟨ha,hb,hc,hd,_⟩,sl,sr,tl,tr⟩:=h
  unfold near34 at ha hb hc hd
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
theorem slide (hp : prob16 p) (h : range34 a b c d s t) :
    q19 p (a + 517*s/1000 + 3*t/500) (b - 32*s/125 + 23*t/1000) (c - 33*s/1000 + 47*t/1000) (d - 21*s/1000 - 57*t/125)+t/1000 ≤ q19 p (a + 517*s/1000) (b - 32*s/125) (c - 33*s/1000) (d - 21*s/1000) + panelGain16 p (1-d) (1-c) (1-b) (1-(a+s)) (1-a) (1-(d-t)) := by
  have nn : 0≤t:=h.2.2.2.1
  have m:=mul_le_mul_of_nonneg_left (rate hp h) nn
  rw [show 1-(d-t)=1-d+t by ring,factorIn16 _ _ _ _ _ _ nn]
  unfold q19 mix19 lineS twoPart16 lineU part gain tollIn SIn16 TIn16 UIn16
  unfold mix19 uS uT uU at m
  linarith only [m]
end SlideIIR34

end
end LimitPath
