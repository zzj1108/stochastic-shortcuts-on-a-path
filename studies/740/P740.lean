import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S740
theorem entry (p : Nat) (t : Int) (a : ((p:Int)+t)%2=0) :
    let h : Nat := if (p:Int)+t=0 then 0 else 1
    let z : Nat := if t=0 then 0 else 1
    let L := p/2+z-h
    p+2*z=2*h+p%2+2*L ∧
    (L=0 ↔ (z=0 ∧ (p=0 ∨ p=2)) ∨ (z=1 ∧ h=1 ∧ p≤1)) ∧
    (t = -1 → 1 ≤ L) := by
  dsimp
  split <;> split <;> omega
theorem balance (P d m b L : Nat) (f : 2224 ≤ b)
    (h : 30*P+2*d=2*b+m+2*L) :
    30*P+2*d=4448+m+2*(b-2224)+2*L ∧ (d=0 → 149 ≤ P) := by omega
#print axioms entry
#print axioms balance
end S740
