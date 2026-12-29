import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S848
theorem low : ∀ i : Fin 4, let t := i.val
    0 < t → t*(8-2*t) ≤ 6 → (t=1 ∨ t=3) ∧ t*(8-2*t)=6 := by decide +kernel
theorem payment (u w l h T r j P m : Nat)
    (a : 319 ≤ u) (b : w ≤ 7) (c : u=w+l+h)
    (d : 48 ≤ h) (e : r ≤ 7)
    (f : 4*l+9*h+T ≤ 10*P+9*m+3*r+j)
    (g : 6*j ≤ 6*T+2*m) : 1467 ≤ 10*(P+m) := by omega
#print axioms low
#print axioms payment
end S848
