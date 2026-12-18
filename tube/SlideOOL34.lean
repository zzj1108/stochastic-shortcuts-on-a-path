import Range34
set_option autoImplicit false
set_option maxHeartbeats 36000000
set_option maxRecDepth 8192
namespace LimitPath
noncomputable section
variable {a b c d s t p : ℝ}
namespace SlideOOL34
def uS (a b c d s t : ℝ) := (-1114000000*a^2 - 2880000000*a*c + 2676000000*a*d - 1303532000*a*s + 6000000000*a*t + 1352000000*a + 729000000*b^2 + 1086000000*b*d + 103965000*b*s - 1996000000*b + 2208000000*c^2 + 617472000*c*s - 2688000000*c - 1529000000*d^2 - 1988713000*d*s - 6000000000*d*t + 2156000000*d + 935279747*s^2 - 3000000000*s*t + 2145250000*s - 3000000000*t^2 + 4000000000*t)/4000000000
def uT (a b c d s t : ℝ) := (-29868000000*a^2 + 43488000000*a*b + 17334000000*a*c + 43962000000*a*d + 12970650000*a*s + 24000000000*a*t - 61584000000*a - 24081000000*b^2 - 1794000000*b*c - 7884000000*b*d - 18565587000*b*s + 22764000000*b - 1233000000*c^2 - 13074000000*c*d - 13890633000*c*s - 6000000000*c*t + 11076000000*c - 1098000000*d^2 - 15210126000*d*s - 18000000000*d*t + 1992000000*d + 4132700269*s^2 - 9000000000*s*t + 30554370000*s - 9000000000*t^2 + 12000000000*t)/12000000000
def uU (a b c d s _t : ℝ) := (2098875000*a^2 - 1653750000*a*b - 2612425125*a*s - 169500000*a + 540000000*b^2 + 573750000*b*c + 534600000*b*s - 1485000000*b - 203625000*c^2 - 166500000*c*d + 66992625*c*s + 493500000*c + 149250000*d^2 + 4708500*d*s - 177000000*d + 576741131*s^2 + 1295017500*s)/1500000000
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
theorem slide (hp : prob16 p) (h : range34 a b c d s t) :
    q19 p (a - 72*s/125) (b + 159*s/1000) (c - 12*s/125) (d - 11*s/500)+s/1000 ≤ q19 p a b c d + panelGain16 p a b c (d+t) (d+t) (a-s) := by
  have nn : 0≤s:=h.2.1
  have m:=mul_le_mul_of_nonneg_left (rate hp h) nn
  rw [factorOut16 _ _ _ _ _ _ nn]
  unfold q19 mix19 lineS twoPart16 lineU part gain tollIn SOut16 TOut16 UOut16
  unfold mix19 uS uT uU at m
  linarith only [m]
end SlideOOL34

end
end LimitPath
