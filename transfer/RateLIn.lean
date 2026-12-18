import Factors16
set_option autoImplicit false
set_option maxHeartbeats 16000000
namespace LimitPath
noncomputable section
variable {a b c d e s p x y : ℝ}

theorem rateLIn (hp : prob16 p)
    (ha : around16 (174771/1000000) a)
    (hb : around16 (281289/1000000) b)
    (hc : around16 (681191/1000000) c)
    (hd : around16 (832689/1000000) d)
    (he : around16 (832689/1000000) e)
    (hs : around16 (1/1000) s) :
    (3/1000)*s≤panelGain16 p a b c d e (a+s) := by
  have hn : 0≤s:=by linarith only [(abs_le.mp hs).1]
  rw [factorIn16 _ _ _ _ _ _ hn,mul_comm (3/1000:ℝ)]
  apply mul_le_mul_of_nonneg_left _ hn
  have zS : -577/12500≤SIn16 a b c d e s := by
    unfold SIn16
    linarith only [(abs_le.mp (times16 ha ha)).2, (abs_le.mp (times16 ha he)).2, (abs_le.mp (times16 ha hs)).2, (abs_le.mp ha).1, (abs_le.mp (times16 he he)).1, (abs_le.mp (times16 he hs)).2, (abs_le.mp he).2, (abs_le.mp (times16 hs hs)).2, (abs_le.mp hs).1]
  have zT : 30251/100000≤TIn16 a b c d e s := by
    unfold TIn16
    linarith only [(abs_le.mp (times16 ha ha)).2, (abs_le.mp (times16 ha hb)).2, (abs_le.mp (times16 ha hc)).2, (abs_le.mp (times16 ha hd)).2, (abs_le.mp (times16 ha hs)).2, (abs_le.mp ha).1, (abs_le.mp (times16 hb hb)).1, (abs_le.mp (times16 hb hs)).2, (abs_le.mp hb).2, (abs_le.mp (times16 hc hc)).1, (abs_le.mp (times16 hc hd)).1, (abs_le.mp (times16 hc hs)).2, (abs_le.mp hc).2, (abs_le.mp (times16 hd hd)).2, (abs_le.mp (times16 hd hs)).1, (abs_le.mp hd).2, (abs_le.mp (times16 hs hs)).1, (abs_le.mp hs).1]
  have zU : -997/10000≤UIn16 a b c d e s := by
    unfold UIn16
    linarith only [(abs_le.mp (times16 ha ha)).1, (abs_le.mp (times16 ha hb)).2, (abs_le.mp (times16 ha hs)).1, (abs_le.mp ha).1, (abs_le.mp (times16 hb hb)).1, (abs_le.mp (times16 hb hs)).2, (abs_le.mp hb).2, (abs_le.mp hs).1]
  obtain ⟨l,r⟩:=hp
  have u : 0≤p*(1-p):=mul_nonneg (by linarith) (by linarith)
  have z : 3/1000≤(1-p)^2*(-577/12500)+p*(1-p)*(30251/100000)+p^2*(-997/10000) := by
    linarith only [l,r,mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr r)]
  exact z.trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_left zS (sq_nonneg _))
    (mul_le_mul_of_nonneg_left zT u)) (mul_le_mul_of_nonneg_left zU (sq_nonneg _)))
#print axioms rateLIn
end
end LimitPath
