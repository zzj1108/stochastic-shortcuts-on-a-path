import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S713
theorem exterior (k d t c : Nat) (a : k ≤ 28)
    (p : 2 ≤ t) (q : t%2=0) (r : t+k ≤ c+d)
    (s : t*(58-t) ≤ c) : 58+k ≤ c+d := by
  by_cases b : t ≤ 56
  · have w : 112 ≤ t*(58-t) := by
      have m := Nat.mul_le_mul_right (t-2) b
      have l : (58-t)*t+t*t=58*t := by rw [← Nat.add_mul]; congr 1; omega
      have e : t*(t-2)+t*2=t*t := by rw [← Nat.mul_add]; congr 1; omega
      have f : 56*(t-2)+56*2=56*t := by rw [← Nat.mul_add]; congr 1; omega
      rw [Nat.mul_comm (58-t)] at l
      omega
    omega
  · omega
#print axioms exterior
end S713
