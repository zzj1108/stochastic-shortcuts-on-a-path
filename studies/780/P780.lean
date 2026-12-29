import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S780
def Cases (B P m : Nat) :=
  (1208 ≤ B ∧ 6 ≤ m) ∨ (1858 ≤ B ∧ 126 ≤ P+m) ∨ (1660 ≤ B ∧ 1624 ≤ m)
theorem join (B P m : Nat) (a : B ≤ 30*P+m) (h : Cases B P m) :
    1208 ≤ 30*P+m ∧ (30*P+m=1208 → 8 ≤ m ∧ P ≤ 40 ∧ B=1208) ∧
    (P=0 → 1208 ≤ m) ∧ (m ≤ 4 → 126 ≤ P+m) := by
  unfold Cases at h
  omega
#print axioms join
end S780
