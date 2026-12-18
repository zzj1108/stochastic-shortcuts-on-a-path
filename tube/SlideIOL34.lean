import Range34
set_option autoImplicit false
set_option maxHeartbeats 36000000
set_option maxRecDepth 8192
namespace LimitPath
noncomputable section
variable {a b c d s t p : ℝ}
namespace SlideIOL34
def uS (a b c d s t : ℝ) := (8000000*a^2 + 3300000000*a*c - 2772000000*a*d - 2499208000*a*s - 6000000000*a*t - 624000000*a - 1343000000*b^2 - 1410000000*b*d + 358613000*b*s + 2988000000*b - 1386000000*c^2 + 898788000*c*s + 1936000000*c + 2427000000*d^2 - 1973049000*d*s + 6000000000*d*t - 3124000000*d - 1283373813*s^2 - 3000000000*s*t + 2313090000*s + 3000000000*t^2 - 4000000000*t)/4000000000
def uT (a b c d s t : ℝ) := (26850000000*a^2 - 46404000000*a*b - 3366000000*a*c - 31938000000*a*d + 10339050000*a*s - 12000000000*a*t + 40680000000*a + 24993000000*b^2 + 1890000000*b*c + 6432000000*b*d - 20535363000*b*s - 21732000000*b - 4365000000*c^2 + 10206000000*c*d - 811149000*c*s + 6000000000*c*t - 7788000000*c - 12114000000*d^2 - 2981274000*d*s - 18000000000*d*t + 16656000000*d + 9368905483*s^2 + 3000000000*s*t + 8133090000*s - 9000000000*t^2 + 12000000000*t)/12000000000
def uU (a b c d s _t : ℝ) := (7225500000*a^2 - 2043000000*a*b + 5018587500*a*s - 4842000000*a + 2025000000*b^2 - 2007000000*b*c - 2034900000*b*s - 24000000*b + 1057500000*c^2 - 108000000*c*d + 223132500*c*s - 1266000000*c + 306000000*d^2 - 4644000*d*s - 324000000*d - 123407237*s^2 + 2456706000*s)/6000000000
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
      (mulRad19 ha hc).1,
      (mulRad19 ha hd).2,
      (mulRad19 ha hs).2,
      (mulRad19 ha ht).2,
      (abs_le.mp ha).2,
      sq_nonneg (b-281289/1000000),
      (mulRad19 hb hc).1,
      (mulRad19 hb hd).2,
      (mulRad19 hb hs).2,
      (abs_le.mp hb).1,
      (mulRad19 hc hc).2,
      (mulRad19 hc hd).1,
      (mulRad19 hc hs).1,
      (mulRad19 hc ht).1,
      (abs_le.mp hc).1,
      sq_nonneg (d-832689/1000000),
      (mulRad19 hd hs).2,
      (mulRad19 hd ht).1,
      (abs_le.mp hd).1,
      (mulRad19 hs hs).2,
      (mulRad19 hs ht).2,
      sl,
      sq_nonneg (t),
      (abs_le.mp ht).2]
  · unfold mix19 uS uT uU
    linarith only [sq_nonneg (a-174771/1000000),
      (mulRad19 ha hb).2,
      (mulRad19 ha hc).1,
      (mulRad19 ha hd).2,
      (mulRad19 ha hs).2,
      (mulRad19 ha ht).2,
      (abs_le.mp ha).1,
      sq_nonneg (b-281289/1000000),
      (mulRad19 hb hc).1,
      (mulRad19 hb hd).2,
      (mulRad19 hb hs).2,
      (abs_le.mp hb).2,
      (mulRad19 hc hc).2,
      (mulRad19 hc hd).1,
      (mulRad19 hc hs).1,
      (mulRad19 hc ht).1,
      (abs_le.mp hc).1,
      sq_nonneg (d-832689/1000000),
      (mulRad19 hd hs).2,
      (mulRad19 hd ht).1,
      (abs_le.mp hd).1,
      (mulRad19 hs hs).2,
      (mulRad19 hs ht).2,
      sl,
      sq_nonneg (t),
      (abs_le.mp ht).2]
  · unfold mix19 uS uT uU
    linarith only [sq_nonneg (a-174771/1000000),
      (mulRad19 ha hb).2,
      (mulRad19 ha hc).1,
      (mulRad19 ha hd).2,
      (mulRad19 ha hs).2,
      (mulRad19 ha ht).2,
      (abs_le.mp ha).1,
      sq_nonneg (b-281289/1000000),
      (mulRad19 hb hc).1,
      (mulRad19 hb hd).2,
      (mulRad19 hb hs).2,
      (abs_le.mp hb).2,
      (mulRad19 hc hc).2,
      (mulRad19 hc hd).1,
      (mulRad19 hc hs).1,
      (mulRad19 hc ht).1,
      (abs_le.mp hc).2,
      sq_nonneg (d-832689/1000000),
      (mulRad19 hd hs).2,
      (mulRad19 hd ht).1,
      (abs_le.mp hd).1,
      (mulRad19 hs hs).2,
      (mulRad19 hs ht).2,
      sl,
      sq_nonneg (t),
      (abs_le.mp ht).2]
theorem slide (hp : prob16 p) (h : range34 a b c d s t) :
    q19 p (a + 517*s/1000) (b - 32*s/125) (c - 33*s/1000) (d - 21*s/1000)+s/1000 ≤ q19 p a b c d + panelGain16 p a b c (d+t) (d+t) (a+s) := by
  have nn : 0≤s:=h.2.1
  have m:=mul_le_mul_of_nonneg_left (rate hp h) nn
  rw [factorIn16 _ _ _ _ _ _ nn]
  unfold q19 mix19 lineS twoPart16 lineU part gain tollIn SIn16 TIn16 UIn16
  unfold mix19 uS uT uU at m
  linarith only [m]
end SlideIOL34

end
end LimitPath
