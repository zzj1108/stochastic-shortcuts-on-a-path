import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S843
theorem gap : ∀ i : Fin 24, let k := 6+2*i.val
    319 ≤ 1+k*(59-k) := by decide +kernel
theorem heavy (u w h N : Nat) (p : u ≤ 318)
    (r : 7 ≤ w → 357 ≤ u) (b : w ≤ 29 → 55 ≤ h)
    (c : 4*u+5*h ≤ 10*N) :
    w ≤ 6 ∧ 55 ≤ h ∧ (287 ≤ u → 142 ≤ N) := by omega
#print axioms gap
#print axioms heavy
end S843
