import Polar
set_option autoImplicit false
set_option maxHeartbeats 9000000
namespace LimitPath
noncomputable section
variable {a x y z : ℝ}

theorem certHigh0 (o : Ordered4 a x y z) :
    -25400/100000<starC false (7/10) (7/10) a x y z := by
  obtain ⟨ha,hx,hy,hz,ht⟩:=o
  have s0:=mul_nonneg (show 0≤1 - a by linarith) (sq_nonneg (a - 7841/50000))
  have s1:=mul_nonneg (show 0≤x by linarith) (sq_nonneg (23617/50000 - x))
  have s2:=mul_nonneg (show 0≤y by linarith) (sq_nonneg (35411/50000 - y))
  have s3:=mul_nonneg (show 0≤z by linarith) (sq_nonneg (88811/100000 - z))
  have s4:=mul_nonneg (show 0≤a - x + 1 by linarith) (sq_nonneg (-a + x - 986/3125))
  have s5:=mul_nonneg (show 0≤a - y + 1 by linarith) (sq_nonneg (-a + y - 2757/5000))
  have s6:=mul_nonneg (show 0≤a - z + 1 by linarith) (sq_nonneg (-a + z - 73129/100000))
  have s7:=mul_nonneg (show 0≤x - y + 1 by linarith) (sq_nonneg (-x + y - 5897/25000))
  have s8:=mul_nonneg (show 0≤x - z + 1 by linarith) (sq_nonneg (-x + z - 41577/100000))
  have s9:=mul_nonneg (show 0≤y - z + 1 by linarith) (sq_nonneg (-y + z - 17989/100000))
  have s10:=sq_nonneg (1974524400000*a - 737920000000*x + 61680000000*y + 83264400000*z - 78693134873)
  have s11:=sq_nonneg (4965335820491600000*x - 3536792427696000000*y - 195653634325200000*z + 333368218728153037)
  have s12:=sq_nonneg (1152195478437123853200000*y - 1150891990684107002000000*z + 206105844485708290208229)
  have s13:=sq_nonneg (25668839540483827364011600000*z - 22797112702504238124759345519)
  simp only [starC,Bool.false_eq_true,if_false,if_true,part,gain]
  linarith only [s0,s1,s2,s3,s4,s5,s6,s7,s8,s9,s10,s11,s12,s13]

theorem certHigh1 (o : Ordered4 a x y z) :
    -25400/100000<starC true (7/10) (7/10) a x y z := by
  obtain ⟨ha,hx,hy,hz,ht⟩:=o
  have s0:=mul_nonneg (show 0≤1 - a by linarith) (sq_nonneg (a - 11389/100000))
  have s1:=mul_nonneg (show 0≤1 - x by linarith) (sq_nonneg (x - 36183/100000))
  have s2:=mul_nonneg (show 0≤y by linarith) (sq_nonneg (17149/25000 - y))
  have s3:=mul_nonneg (show 0≤z by linarith) (sq_nonneg (17601/20000 - z))
  have s4:=mul_nonneg (show 0≤a - x + 1 by linarith) (sq_nonneg (-a + x - 12397/50000))
  have s5:=mul_nonneg (show 0≤x - y + 1 by linarith) (sq_nonneg (-x + y - 32413/100000))
  have s6:=mul_nonneg (show 0≤x - z + 1 by linarith) (sq_nonneg (-x + z - 25911/50000))
  have s7:=mul_nonneg (show 0≤y - z + 1 by linarith) (sq_nonneg (-y + z - 19409/100000))
  have s8:=sq_nonneg (1230040000*a - 504120000*x + 42324121)
  have s9:=sq_nonneg (282534832800000*x - 216327134800000*y + 6723398640000*z + 40251035205563)
  have s10:=sq_nonneg (288351423922720000*y - 296593586862384000*z + 63221501053948507)
  have s11:=sq_nonneg (24465741999670888560000*z - 21530729096696988223807)
  simp only [starC,Bool.false_eq_true,if_false,if_true,part,gain]
  linarith only [s0,s1,s2,s3,s4,s5,s6,s7,s8,s9,s10,s11]

theorem certHigh (j : Bool) (o : Ordered4 a x y z) :
    -25400/100000<starC j (7/10) (7/10) a x y z := by
  cases j
  · exact certHigh0 o
  · exact certHigh1 o
#print axioms certHigh
end
end LimitPath
