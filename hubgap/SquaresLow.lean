import Polar
set_option autoImplicit false
set_option maxHeartbeats 9000000
namespace LimitPath
noncomputable section
variable {a x y z : ℝ}

theorem certLow0 (o : Ordered4 a x y z) :
    -30295/100000<starC false (19/50) (19/50) a x y z := by
  obtain ⟨ha,hx,hy,hz,ht⟩:=o
  have s0:=mul_nonneg (show 0≤1 - a by linarith) (sq_nonneg (a - 19057/100000))
  have s1:=mul_nonneg (show 0≤x by linarith) (sq_nonneg (30461/50000 - x))
  have s2:=mul_nonneg (show 0≤y by linarith) (sq_nonneg (7701/10000 - y))
  have s3:=mul_nonneg (show 0≤z by linarith) (sq_nonneg (87697/100000 - z))
  have s4:=mul_nonneg (show 0≤a - x + 1 by linarith) (sq_nonneg (-a + x - 8373/20000))
  have s5:=mul_nonneg (show 0≤a - y + 1 by linarith) (sq_nonneg (-a + y - 57953/100000))
  have s6:=mul_nonneg (show 0≤a - z + 1 by linarith) (sq_nonneg (-a + z - 429/625))
  have s7:=mul_nonneg (show 0≤x - y + 1 by linarith) (sq_nonneg (-x + y - 2011/12500))
  have s8:=mul_nonneg (show 0≤x - z + 1 by linarith) (sq_nonneg (-x + z - 1071/4000))
  have s9:=mul_nonneg (show 0≤y - z + 1 by linarith) (sq_nonneg (-y + z - 10687/100000))
  have s10:=sq_nonneg (13902327600000*a - 4067500000000*x + 2465430000000*y + 3582608000000*z - 5211156050373)
  have s11:=sq_nonneg (336518641296321200000*x - 397742264267640000000*y - 117315947762390000000*z + 204176665827251130209)
  have s12:=sq_nonneg (198840181595925475460400000*y - 339869502377010074124400000*z + 144930592552299590934055257)
  have s13:=sq_nonneg (118750016357354768635064711600000*z - 104136556522052541182692145807963)
  simp only [starC,Bool.false_eq_true,if_false,if_true,part,gain]
  linarith only [s0,s1,s2,s3,s4,s5,s6,s7,s8,s9,s10,s11,s12,s13]

theorem certLow1 (o : Ordered4 a x y z) :
    -30295/100000<starC true (19/50) (19/50) a x y z := by
  obtain ⟨ha,hx,hy,hz,ht⟩:=o
  have s0:=mul_nonneg (show 0≤1 - a by linarith) (sq_nonneg (a - 2183/20000))
  have s1:=mul_nonneg (show 0≤1 - x by linarith) (sq_nonneg (x - 34553/100000))
  have s2:=mul_nonneg (show 0≤y by linarith) (sq_nonneg (74227/100000 - y))
  have s3:=mul_nonneg (show 0≤z by linarith) (sq_nonneg (86217/100000 - z))
  have s4:=mul_nonneg (show 0≤a - x + 1 by linarith) (sq_nonneg (-a + x - 11819/50000))
  have s5:=mul_nonneg (show 0≤x - y + 1 by linarith) (sq_nonneg (-x + y - 19837/50000))
  have s6:=mul_nonneg (show 0≤x - z + 1 by linarith) (sq_nonneg (-x + z - 3229/6250))
  have s7:=mul_nonneg (show 0≤y - z + 1 by linarith) (sq_nonneg (-y + z - 1199/10000))
  have s8:=sq_nonneg (6392200000*a - 2636200000*x + 213169389)
  have s9:=sq_nonneg (1077497671100000*x - 1237609822500000*y + 123650716800000*z + 439688294062109)
  have s10:=sq_nonneg (1879915804431112600000*y - 2142951534023607000000*z + 452202401310374899397)
  have s11:=sq_nonneg (165031652857950422980400000*z - 142284640557424697569227867)
  simp only [starC,Bool.false_eq_true,if_false,if_true,part,gain]
  linarith only [s0,s1,s2,s3,s4,s5,s6,s7,s8,s9,s10,s11]

theorem certLow (j : Bool) (o : Ordered4 a x y z) :
    -30295/100000<starC j (19/50) (19/50) a x y z := by
  cases j
  · exact certLow0 o
  · exact certLow1 o
#print axioms certLow
end
end LimitPath
