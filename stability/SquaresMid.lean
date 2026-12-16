import Polar
set_option autoImplicit false
set_option maxHeartbeats 9000000
namespace LimitPath
noncomputable section
variable {a x y z : ℝ}

theorem certMid0 (o : Ordered4 a x y z) :
    -27500/100000<starC false (19/50) (7/10) a x y z := by
  obtain ⟨ha,hx,hy,hz,ht⟩:=o
  have s0:=mul_nonneg (show 0≤1 - a by linarith) (sq_nonneg (a - 17357/100000))
  have s1:=mul_nonneg (show 0≤x by linarith) (sq_nonneg (26439/50000 - x))
  have s2:=mul_nonneg (show 0≤y by linarith) (sq_nonneg (37043/50000 - y))
  have s3:=mul_nonneg (show 0≤z by linarith) (sq_nonneg (44271/50000 - z))
  have s4:=mul_nonneg (show 0≤a - x + 1 by linarith) (sq_nonneg (-a + x - 35521/100000))
  have s5:=mul_nonneg (show 0≤a - y + 1 by linarith) (sq_nonneg (-a + y - 56729/100000))
  have s6:=mul_nonneg (show 0≤a - z + 1 by linarith) (sq_nonneg (-a + z - 14237/20000))
  have s7:=mul_nonneg (show 0≤x - y + 1 by linarith) (sq_nonneg (-x + y - 2651/12500))
  have s8:=mul_nonneg (show 0≤x - z + 1 by linarith) (sq_nonneg (-x + z - 2229/6250))
  have s9:=mul_nonneg (show 0≤y - z + 1 by linarith) (sq_nonneg (-y + z - 1807/12500))
  have s10:=sq_nonneg (24594554800000*a - 8687400000000*x + 1857204000000*y + 2364246000000*z - 3144729538349)
  have s11:=sq_nonneg (6866451558598650000*x - 5554653297763500000*y - 974641679248550000*z + 1347239368806893401)
  have s12:=sq_nonneg (6385209452989350486950000*y - 7396196913783662124150000*z + 1818368544774849254825779)
  have s13:=sq_nonneg (141754875043993277739994255400000*z - 125513281947382806082388524291567)
  simp only [starC,Bool.false_eq_true,if_false,if_true,part,gain]
  linarith only [s0,s1,s2,s3,s4,s5,s6,s7,s8,s9,s10,s11,s12,s13]

theorem certMid1 (o : Ordered4 a x y z) :
    -27500/100000<starC true (19/50) (7/10) a x y z := by
  obtain ⟨ha,hx,hy,hz,ht⟩:=o
  have s0:=mul_nonneg (show 0≤1 - a by linarith) (sq_nonneg (a - 349/3125))
  have s1:=mul_nonneg (show 0≤1 - x by linarith) (sq_nonneg (x - 35421/100000))
  have s2:=mul_nonneg (show 0≤y by linarith) (sq_nonneg (4467/6250 - y))
  have s3:=mul_nonneg (show 0≤z by linarith) (sq_nonneg (87331/100000 - z))
  have s4:=mul_nonneg (show 0≤a - x + 1 by linarith) (sq_nonneg (-a + x - 24253/100000))
  have s5:=mul_nonneg (show 0≤x - y + 1 by linarith) (sq_nonneg (-x + y - 36051/100000))
  have s6:=mul_nonneg (show 0≤x - z + 1 by linarith) (sq_nonneg (-x + z - 5191/10000))
  have s7:=mul_nonneg (show 0≤y - z + 1 by linarith) (sq_nonneg (-y + z - 15859/100000))
  have s8:=sq_nonneg (15031760000*a - 6179280000*x + 510033953)
  have s9:=sq_nonneg (87091322782400000*x - 78629257590000000*y + 4952589126000000*z + 21027137868985959)
  have s10:=sq_nonneg (33669044779784167600000*y - 38413603847073548400000*z + 9483693496000270471533)
  have s11:=sq_nonneg (19103694558446543581132400000*z - 16683638086908400843353634061)
  simp only [starC,Bool.false_eq_true,if_false,if_true,part,gain]
  linarith only [s0,s1,s2,s3,s4,s5,s6,s7,s8,s9,s10,s11]

theorem certMid (j : Bool) (o : Ordered4 a x y z) :
    -27500/100000<starC j (19/50) (7/10) a x y z := by
  cases j
  · exact certMid0 o
  · exact certMid1 o
#print axioms certMid
end
end LimitPath
