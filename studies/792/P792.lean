import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S792
def W (s x : Nat) := 3250*(4*s+x)-(2*s+x)*(2*s+x)
def G (s x k : Nat) := 3250*(233-4*k)-115*(2*s+x)
def fails (s x k : Nat) : Prop :=
  225*(3250-x)*W s x < x*(G s x k*G s x k)
theorem variance (s t x : Nat) (h : s ≤ t) (b : 2*t+x ≤ 3250) :
    W s x ≤ W t x := by
  let v := 2*s+x
  let w := 2*t+x
  have p : w*w ≤ v*v+6500*(w-v) := by
    calc
      w*w = (v+(w-v))*(v+(w-v)) := by
        rw [Nat.add_sub_of_le (show v ≤ w by unfold v w; omega)]
      _ = v*v+(v+(v+(w-v)))*(w-v) := by
        simp only [Nat.add_mul, Nat.mul_add,Nat.mul_comm (w-v) v]
        omega
      _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_right _
        (show v+(v+(w-v)) ≤ 6500 by unfold v w; omega)) _
  unfold v w at p
  unfold W
  omega
theorem back (s t x k : Nat) (a : s ≤ t) (b : 2*t+x ≤ 3250)
    (p : fails t x k) : fails s x k := by
  have c : G t x k ≤ G s x k := by unfold G; omega
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (variance s t x a b))
    (Nat.lt_of_lt_of_le p (Nat.mul_le_mul_left x (Nat.mul_le_mul c c)))
#print axioms variance
#print axioms back
end S792
