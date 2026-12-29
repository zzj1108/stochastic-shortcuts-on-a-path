import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S717
theorem middle : ∀ w : Fin 58, 31 ≤ w.val →
    1767 ≤ 30*w.val+w.val*(58-w.val) := by decide +kernel
theorem compress (w c e : Nat) (a : w ≤ 57)
    (b : c+e ≤ 870) (r : 30*w ≤ c+2*e)
    (d : w*(58-w) ≤ c) (f : c=w*(58-w) → e=0) :
    w ≤ 29 := by
  by_cases u : 31 ≤ w
  · have t : 1767 ≤ 30*w+w*(58-w) := middle ⟨w,by omega⟩ u
    omega
  by_cases v : w=30
  · subst w; omega
  · omega
#print axioms middle
#print axioms compress
end S717
