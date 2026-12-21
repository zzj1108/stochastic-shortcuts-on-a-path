import Std
namespace Study395

set_option exponentiation.threshold 1000000
def fac : Nat → Nat
  | 0 => 1
  | n+1 => (n+1)*fac n

theorem repeatBudget : (3250*fac 57)^2073 < 2^551733 := by decide +kernel

theorem gap (d k r : Nat) (lo : 2492703≤d) (ker : k≤1177*1540)
    (rank : d=r+k) : 680123≤r ∧ 3250+124424+551733+716≤r := by omega

theorem failures (agree disagree : Nat) (total : agree+disagree=3250)
    (no : agree<2073) : 1178≤disagree := by omega

-- audit
#print axioms repeatBudget
#print axioms gap
#print axioms failures
end Study395
