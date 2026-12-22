import Std
namespace Study490

def moment (k : Nat) : Int :=
  54^k+55*(-2)^k+55*0^k+54*(-1)^k+1562*7^k+1353*(-8)^k
theorem moments : moment 0=3080 ∧ moment 1=0 ∧ moment 2=3080*54 ∧ moment 3=0 ∧
    moment 4=3080*54*107 := by decide
theorem square (c : Nat) (h : 2≤c) : c<c*c := by
  have a := Nat.mul_le_mul_left c h
  omega
theorem certificate : 6*3080=166*110+220 ∧ 54*2=108 ∧ 6+159=163+2 := by decide
theorem threshold (c s : Int) (a : 0≤4-2*s) (b : 0≤4+2*s) :
    (s=56-c → 54≤c ∧ c≤58) ∧ (s=6-c → 4≤c ∧ c≤8) := by omega

-- audit
#print axioms moments
#print axioms square
#print axioms certificate
#print axioms threshold
end Study490
