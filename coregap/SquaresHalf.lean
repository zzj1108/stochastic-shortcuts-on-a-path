import Polar
set_option autoImplicit false
set_option maxHeartbeats 9000000
namespace LimitPath
noncomputable section
variable {a x y z : ℝ}

theorem certHalf0 (o : Ordered4 a x y z) :
    -28075/100000<starC false (1/2) (1/2) a x y z := by
  obtain ⟨ha,hx,hy,hz,ht⟩:=o
  have s0:=mul_nonneg (show 0≤1 - a by linarith) (sq_nonneg (a - 17959/100000))
  have s1:=mul_nonneg (show 0≤x by linarith) (sq_nonneg (1732/3125 - x))
  have s2:=mul_nonneg (show 0≤y by linarith) (sq_nonneg (75081/100000 - y))
  have s3:=mul_nonneg (show 0≤z by linarith) (sq_nonneg (88401/100000 - z))
  have s4:=mul_nonneg (show 0≤a - x + 1 by linarith) (sq_nonneg (-a + x - 7493/20000))
  have s5:=mul_nonneg (show 0≤a - y + 1 by linarith) (sq_nonneg (-a + y - 28561/50000))
  have s6:=mul_nonneg (show 0≤a - z + 1 by linarith) (sq_nonneg (-a + z - 35221/50000))
  have s7:=mul_nonneg (show 0≤x - y + 1 by linarith) (sq_nonneg (-x + y - 19657/100000))
  have s8:=mul_nonneg (show 0≤x - z + 1 by linarith) (sq_nonneg (-x + z - 32977/100000))
  have s9:=mul_nonneg (show 0≤y - z + 1 by linarith) (sq_nonneg (-y + z - 333/2500))
  have s10:=sq_nonneg (1468860000*a - 501400000*x + 142440000*y + 204420000*z - 273605333)
  have s11:=sq_nonneg (1719473543600000*x - 1639945927200000*y - 295095699600000*z + 539120524899891)
  have s12:=sq_nonneg (7051008794333850000*y - 9126405524910650000*z + 2773996565709816447)
  have s13:=sq_nonneg (693799361828842697200000*z - 613332255214551090812943)
  simp only [starC,Bool.false_eq_true,if_false,if_true,part,gain]
  linarith only [s0,s1,s2,s3,s4,s5,s6,s7,s8,s9,s10,s11,s12,s13]

theorem certHalf1 (o : Ordered4 a x y z) :
    -28075/100000<starC true (1/2) (1/2) a x y z := by
  obtain ⟨ha,hx,hy,hz,ht⟩:=o
  have s0:=mul_nonneg (show 0≤1 - a by linarith) (sq_nonneg (a - 11107/100000))
  have s1:=mul_nonneg (show 0≤1 - x by linarith) (sq_nonneg (x - 35213/100000))
  have s2:=mul_nonneg (show 0≤y by linarith) (sq_nonneg (7217/10000 - y))
  have s3:=mul_nonneg (show 0≤z by linarith) (sq_nonneg (87097/100000 - z))
  have s4:=mul_nonneg (show 0≤a - x + 1 by linarith) (sq_nonneg (-a + x - 12053/50000))
  have s5:=mul_nonneg (show 0≤x - y + 1 by linarith) (sq_nonneg (-x + y - 36957/100000))
  have s6:=mul_nonneg (show 0≤x - z + 1 by linarith) (sq_nonneg (-x + z - 12971/25000))
  have s7:=mul_nonneg (show 0≤y - z + 1 by linarith) (sq_nonneg (-y + z - 14927/100000))
  have s8:=sq_nonneg (6294200000*a - 2589400000*x + 212602157)
  have s9:=sq_nonneg (47120719600000*x - 44779227600000*y + 3234074400000*z + 12908534596501)
  have s10:=sq_nonneg (4074422384784400000*y - 4704902801197200000*z + 1157519254930405951)
  have s11:=sq_nonneg (3614678085468645200000*z - 3148314721616566818461)
  simp only [starC,Bool.false_eq_true,if_false,if_true,part,gain]
  linarith only [s0,s1,s2,s3,s4,s5,s6,s7,s8,s9,s10,s11]

theorem certHalf (j : Bool) (o : Ordered4 a x y z) :
    -28075/100000<starC j (1/2) (1/2) a x y z := by
  cases j
  · exact certHalf0 o
  · exact certHalf1 o
#print axioms certHalf
end
end LimitPath
