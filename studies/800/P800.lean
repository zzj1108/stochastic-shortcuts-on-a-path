import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S800
def Branch (P d m b B : Nat) : Prop :=
  (0 < B ∧ 1208 ≤ B ∧ (m ≤ 4 → 1858 ≤ B ∧ 126 ≤ P+m)) ∨
  (B=0 ∧ 2229 ≤ b ∧ 4458+m ≤ 30*P+2*d ∧ 2266 ≤ 5*P+2*d)
theorem mainBound (P d m b B L : Nat) (p : Branch P d m b B)
    (a : b+L=30*P+d) (c : B ≤ b) (e : B ≤ 30*P+m) (n : m ≤ d)
    (zero : P=0 → m=B ∧ d=b) :
    1208+L ≤ 30*P+d ∧ (d=0 → 126 ≤ P) ∧
    (d=0 → B=0 → 454 ≤ P) ∧
    (30*P+d=1208 → B=1208 ∧ b=1208 ∧ L=0 ∧ m=d ∧ P ≤ 40) ∧
    (P=0 → 1208 ≤ m ∨ (m=0 ∧ 2229 ≤ d)) ∧
    (m ≤ 1207 → d ≤ 2228 → 0 < P) := by
  unfold Branch at p
  rcases p with h|h <;> omega
#print axioms mainBound
end S800
