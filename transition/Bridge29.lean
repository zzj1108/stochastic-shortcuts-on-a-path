import BalanceA29
import BalanceX29
import BalanceY29
import BalanceZ29
set_option autoImplicit false
set_option maxHeartbeats 8000000
namespace LimitPath
noncomputable section
open Filter Topology

theorem disk_real29 (p : ℝ) (w : Output4) :
    embed29 (extract29 (diskMap29 p (embed29 w))) = diskMap29 p (embed29 w) := by
  simp only [diskMap29,extract29,embed29,rowA29,tailA29,rowA29_1,rowA29_2,rowA29_3,rowA29_4,
    rowX29,tailX29,rowX29_1,rowX29_2,rowX29_3,rowX29_4,
    rowY29,tailY29,rowY29_1,rowY29_2,rowY29_3,rowY29_4,
    rowZ29,tailZ29,rowZ29_1,rowZ29_2,rowZ29_3,rowZ29_4,
    ←Complex.ofReal_mul,←Complex.ofReal_add,Complex.ofReal_re]

/-- The normalized map from the stationary problem is the real restriction. -/
theorem bridge29 (p : ℝ) (w : Output4) :
    diskMap29 p (embed29 w) = embed29 (map28 p w) := by
  obtain ⟨a,b,c,d⟩:=solve_star (balanceA29 p w) (balanceX29 p w)
    (balanceY29 p w) (balanceZ29 p w)
  have e : extract29 (diskMap29 p (embed29 w)) = map28 p w := by
    unfold map28 predicted correction apply5
    exact Prod.ext a (Prod.ext (b.trans (by rw [a];rfl))
      (Prod.ext (c.trans (by rw [a];rfl)) (d.trans (by rw [a];rfl))))
  exact (disk_real29 p w).symm.trans (congrArg embed29 e)

#print axioms bridge29
end
end LimitPath
