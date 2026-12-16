import PairDefs
set_option autoImplicit false
set_option maxHeartbeats 30000000
namespace LimitPath
noncomputable section
open intervalIntegral
variable {a b c d s x y : ℝ} {m : D}

theorem cellsOut (a c d s : ℝ) (nn : 0≤s) :
    cells16 (a-s) a c d s s 0 0 s s=area base+part a c+part c d+s*tollOut a c d s := by
  rw [straight_area]
  simp only [cells16,rect16]
  have g1 : |(a-s)-((a-s)+s)-0+s|=0 := by rw [show (a-s)-((a-s)+s)-0+s=0 by ring,abs_zero]
  have g2 : |((a-s)+s)-((a-s)+s)-s+s|=0 := by rw [show ((a-s)+s)-((a-s)+s)-s+s=0 by ring,abs_zero]
  have g3 : |((a-s)+s)-((a-s)+0)-s+0|=0 := by rw [show ((a-s)+s)-((a-s)+0)-s+0=0 by ring,abs_zero]
  have g4 : |((a-s)+0)-((a-s)+(1-d+0))-0+(1-d+0)|=0 := by rw [show ((a-s)+0)-((a-s)+(1-d+0))-0+(1-d+0)=0 by ring,abs_zero]
  have g5 : |(a-s)-0-((a-s)+s)+s|=0 := by rw [show (a-s)-0-((a-s)+s)+s=0 by ring,abs_zero]
  have g6 : |s-s-0+0|=0 := by rw [show s-s-0+0=0 by ring,abs_zero]
  have g7 : |s-0-0+s|=2*s := by rw [abs_of_nonneg (by linarith only [nn])];ring
  have g8 : |0-(1-d+0)-s+(1-d+s)|=0 := by rw [show 0-(1-d+0)-s+(1-d+s)=0 by ring,abs_zero]
  have g9 : |((a-s)+s)-s-((a-s)+s)+s|=0 := by rw [show ((a-s)+s)-s-((a-s)+s)+s=0 by ring,abs_zero]
  have g10 : |s-0-s+0|=0 := by rw [show s-0-s+0=0 by ring,abs_zero]
  have g11 : |0-s-0+s|=0 := by rw [show 0-s-0+s=0 by ring,abs_zero]
  have g12 : |s-(1-d+s)-s+(1-d+s)|=0 := by rw [show s-(1-d+s)-s+(1-d+s)=0 by ring,abs_zero]
  have g13 : |((a-s)+s)-s-((a-s)+0)+0|=0 := by rw [show ((a-s)+s)-s-((a-s)+0)+0=0 by ring,abs_zero]
  have g14 : |0-0-s+s|=0 := by rw [show 0-0-s+s=0 by ring,abs_zero]
  have g15 : |s-(1-d+s)-0+(1-d)|=0 := by rw [show s-(1-d+s)-0+(1-d)=0 by ring,abs_zero]
  have g16 : |((a-s)+0)-0-((a-s)+(1-d+0))+(1-d+0)|=0 := by rw [show ((a-s)+0)-0-((a-s)+(1-d+0))+(1-d+0)=0 by ring,abs_zero]
  have g17 : |0-s-(1-d+0)+(1-d+s)|=0 := by rw [show 0-s-(1-d+0)+(1-d+s)=0 by ring,abs_zero]
  have g18 : |s-s-(1-d+s)+(1-d+s)|=0 := by rw [show s-s-(1-d+s)+(1-d+s)=0 by ring,abs_zero]
  have g19 : |s-0-(1-d+s)+(1-d)|=0 := by rw [show s-0-(1-d+s)+(1-d)=0 by ring,abs_zero]
  simp only [g1,g2,g3,g4,g5,g6,g7,g8,g9,g10,g11,g12,g13,g14,g15,g16,g17,g18,g19]
  unfold self16 tent part gain tollOut
  ring
#print axioms cellsOut
end
end LimitPath
