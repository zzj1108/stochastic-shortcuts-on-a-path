import Std
namespace Study397

set_option exponentiation.threshold 1000000
def fac : Nat → Nat
  | 0 => 1
  | n+1 => (n+1)*fac n

theorem counts : (3250*fac 57)^2250<2^598842 ∧
    24^10000<2^45850 ∧ 25^10000<2^589*24^10000 := by decide +kernel

theorem errors (sum least : Nat) (l : sum≤703000) (occ : 57*least≤3*sum) :
    least≤37000 := by omega
theorem budget (dim : Nat) (lo : 2492703≤dim+1000*1540) :
    (3250+6+124424+598842+421)*10000+45850*37000<9411*dim := by omega

theorem spread (total high : Nat)
    (peel : high≤1000 → total≤2250*312) (far : 703001≤total) : 1001≤high := by
  by_cases h : high≤1000
  · have := peel h
    omega
  · omega

-- audit
#print axioms counts
#print axioms errors
#print axioms budget
#print axioms spread
end Study397
