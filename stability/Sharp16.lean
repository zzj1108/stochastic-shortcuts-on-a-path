import Dom16
set_option autoImplicit false
set_option maxHeartbeats 12000000
namespace LimitPath
noncomputable section
open intervalIntegral
variable {a b c d s x y : ℝ} {m : D}

variable {i j k l : ℝ}

theorem sharp16 (h : CoreBest16 a b c d) (g : zone16 i j k l x y) :
    energy (braid a b c d) (1/4)+norm16 (i-a) (j-b) (k-c) (l-d)/48+
      3/4000*(|x-i|+|y-l|)≤energy (layout16 i j k l x y) (1/4) := by
  have f:=middle16 h.1 g.1
  have e:=h.2 _ _ _ _ (mid16 h.1 g.1)
  have t:=saves16 (by norm_num [prob16] : prob16 (1/4)) g
  rw [quarter16 (order16 g.1)] at t
  rw [quarter16 (order16 h.1)]
  linarith only [f,e,t]

#print axioms sharp16
end
end LimitPath
