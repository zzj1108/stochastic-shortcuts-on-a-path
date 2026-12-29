import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S796
def tails (r : Nat) := (if 13 ≤ r then 1 else 0)+(if 16 ≤ r then 1 else 0)+
  (if 19 ≤ r then 1 else 0)+(if 22 ≤ r then 1 else 0)
theorem threshold (r : Nat) : 0 < tails r → 10+3*tails r ≤ r := by
  unfold tails
  split <;> split <;> split <;> split <;> omega
theorem price (r c t : Nat) (u : r ≤ 3*t+c) (b : 0 < r → c=0 → 4 ≤ t) :
    (if 0 < r then 12 else 0)+3*tails r+
      (if 0 < tails r ∧ 0 < c then 6 else 0) ≤
    3*t+(if 0 < c then 12 else 0)+(c-4) := by
  have p := threshold r
  repeat' first | split | omega
#print axioms threshold
#print axioms price
end S796
