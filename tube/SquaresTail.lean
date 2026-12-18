import Polar
set_option autoImplicit false
set_option maxHeartbeats 9000000
namespace LimitPath
noncomputable section
variable {a x y z : ℝ}

theorem certTail0 (o : Ordered4 a x y z) :
    -23600/100000<starC false (7/10) (1) a x y z := by
  obtain ⟨ha,hx,hy,hz,ht⟩:=o
  have s0:=mul_nonneg (show 0≤1 - a by linarith) (sq_nonneg (a - 13481/100000))
  have s1:=mul_nonneg (show 0≤y by linarith) (sq_nonneg (66681/100000 - y))
  have s2:=mul_nonneg (show 0≤z by linarith) (sq_nonneg (44313/50000 - z))
  have s3:=mul_nonneg (show 0≤a - x + 1 by linarith) (sq_nonneg (-a + x - 13923/50000))
  have s4:=mul_nonneg (show 0≤a - y + 1 by linarith) (sq_nonneg (-a + y - 133/250))
  have s5:=mul_nonneg (show 0≤x - y + 1 by linarith) (sq_nonneg (-x + y - 12677/50000))
  have s6:=mul_nonneg (show 0≤x - z + 1 by linarith) (sq_nonneg (-x + z - 47299/100000))
  have s7:=mul_nonneg (show 0≤y - z + 1 by linarith) (sq_nonneg (-y + z - 4389/20000))
  have s8:=sq_nonneg (170996800000*a - 66462000000*x + 1440000000*y + 3454041433)
  have s9:=sq_nonneg (5967372375600000*x - 3550327302880000*y - 69279353520000*z - 37419084545041)
  have s10:=sq_nonneg (3417084586628785840000*y - 2874817046092022640000*z + 269314620493838574739)
  have s11:=sq_nonneg (3444247449849235972939400000*z - 3052439369167541208653580661)
  simp only [starC,Bool.false_eq_true,if_false,if_true,part,gain]
  linarith only [s0,s1,s2,s3,s4,s5,s6,s7,s8,s9,s10,s11]

theorem certTail1 (o : Ordered4 a x y z) :
    -23600/100000<starC true (7/10) (1) a x y z := by
  obtain ⟨ha,hx,hy,hz,ht⟩:=o
  have s0:=mul_nonneg (show 0≤1 - a by linarith) (sq_nonneg (a - 11559/100000))
  have s1:=mul_nonneg (show 0≤1 - x by linarith) (sq_nonneg (x - 18387/50000))
  have s2:=mul_nonneg (show 0≤y by linarith) (sq_nonneg (65751/100000 - y))
  have s3:=mul_nonneg (show 0≤z by linarith) (sq_nonneg (44149/50000 - z))
  have s4:=mul_nonneg (show 0≤a - x + 1 by linarith) (sq_nonneg (-a + x - 5043/20000))
  have s5:=mul_nonneg (show 0≤x - y + 1 by linarith) (sq_nonneg (-x + y - 28977/100000))
  have s6:=mul_nonneg (show 0≤x - z + 1 by linarith) (sq_nonneg (-x + z - 12881/25000))
  have s7:=mul_nonneg (show 0≤y - z + 1 by linarith) (sq_nonneg (-y + z - 22547/100000))
  have s8:=sq_nonneg (72753200000*a - 29742000000*x + 2526895173)
  have s9:=sq_nonneg (89450130534400*x - 61179620944000*y + 665255260800*z + 6744144641697)
  have s10:=sq_nonneg (1469202805450414800000*y - 1295836004486845200000*z + 178159967340004784887)
  have s11:=sq_nonneg (1014667783953212774200000*z - 895917002087536676990779)
  simp only [starC,Bool.false_eq_true,if_false,if_true,part,gain]
  linarith only [s0,s1,s2,s3,s4,s5,s6,s7,s8,s9,s10,s11]

theorem certTail (j : Bool) (o : Ordered4 a x y z) :
    -23600/100000<starC j (7/10) (1) a x y z := by
  cases j
  · exact certTail0 o
  · exact certTail1 o
#print axioms certTail
end
end LimitPath
