import PairSites
import RawX17
set_option autoImplicit false
set_option maxHeartbeats 30000000
namespace LimitPath
noncomputable section
open intervalIntegral
variable {a b c d s x y z l r : ℝ} {m : D}

theorem cellsX17 (a b c d s : ℝ) (nn : 0≤s) :
    cells16 a b c d s 0 s s 0 s=rawX17 a (1-d) (b-a) (c-b) (d-c) s := by
  simp only [cells16,rect16]
  have g1 : |a-(a+s)-0+s|=0 := by rw [show a-(a+s)-0+s=0 by ring,abs_zero]
  have g2 : |(a+s)-(a+0)-s+0|=0 := by rw [show (a+s)-(a+0)-s+0=0 by ring,abs_zero]
  have g3 : |(a+0)-(a+s)-0+s|=0 := by rw [show (a+0)-(a+s)-0+s=0 by ring,abs_zero]
  have g4 : |(a+s)-(a+(1-d+s))-s+(1-d+s)|=0 := by rw [show (a+s)-(a+(1-d+s))-s+(1-d+s)=0 by ring,abs_zero]
  have g5 : |a-0-(a+s)+s|=0 := by rw [show a-0-(a+s)+s=0 by ring,abs_zero]
  have g6 : |s-0-0+s|=2*s := by rw [abs_of_nonneg (by linarith only [nn])];ring
  have g7 : |0-s-s+0|=2*s := by rw [abs_of_nonpos (by linarith only [nn])];ring
  have g8 : |s-(1-d+s)-0+(1-d+0)|=0 := by rw [show s-(1-d+s)-0+(1-d+0)=0 by ring,abs_zero]
  have g9 : |(a+s)-s-(a+0)+0|=0 := by rw [show (a+s)-s-(a+0)+0=0 by ring,abs_zero]
  have g10 : |0-(1-d+0)-s+(1-d+s)|=0 := by rw [show 0-(1-d+0)-s+(1-d+s)=0 by ring,abs_zero]
  have g11 : |(a+0)-0-(a+s)+s|=0 := by rw [show (a+0)-0-(a+s)+s=0 by ring,abs_zero]
  have g12 : |s-(1-d+s)-0+(1-d)|=0 := by rw [show s-(1-d+s)-0+(1-d)=0 by ring,abs_zero]
  have g13 : |(a+s)-s-(a+(1-d+s))+(1-d+s)|=0 := by rw [show (a+s)-s-(a+(1-d+s))+(1-d+s)=0 by ring,abs_zero]
  have g14 : |s-0-(1-d+s)+(1-d+0)|=0 := by rw [show s-0-(1-d+s)+(1-d+0)=0 by ring,abs_zero]
  have g15 : |0-s-(1-d+0)+(1-d+s)|=0 := by rw [show 0-s-(1-d+0)+(1-d+s)=0 by ring,abs_zero]
  have g16 : |s-0-(1-d+s)+(1-d)|=0 := by rw [show s-0-(1-d+s)+(1-d)=0 by ring,abs_zero]
  simp only [g1,g2,g3,g4,g5,g6,g7,g8,g9,g10,g11,g12,g13,g14,g15,g16]
  unfold self16 tent rawX17 tails17 gap17
  ring

#print axioms cellsX17
end
end LimitPath
