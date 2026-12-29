import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S750
def Bounds (P d m b B L : Nat) : Prop :=
  m ≤ d ∧ b+L=30*P+d ∧ B ≤ b ∧ B ≤ 30*P+m ∧
  (B=0 → 2224 ≤ b ∧ 4448+m ≤ 30*P+2*d ∧ 2154 ≤ 5*P+2*d) ∧
  (0 < B → 872 ≤ B ∧ (m ≤ 4 → 1858 ≤ B ∧ 126 ≤ P+m))
theorem results (P d m b B L : Nat) (h : Bounds P d m b B L) :
    872+L ≤ 30*P+d ∧
    (30*P+d=872 → m=d ∧ P ≤ 28 ∧ 32 ≤ m ∧ B=872 ∧ L=0) ∧
    (d=0 → 126 ≤ P ∧ (B=0 → 431 ≤ P)) ∧
    (P=0 → 872 ≤ m ∨ 2224 ≤ d) ∧
    (m ≤ 871 → d ≤ 2223 → 0 < P) := by
  unfold Bounds at h
  omega
theorem noCopy (p e : Nat) (t : Int) (a : (p:Int)+t+e=1540) (b : p=0) :
    (e=1540 ↔ t=0) ∧ (e:Int)%2=t%2 := by omega
#print axioms results
#print axioms noCopy
end S750
