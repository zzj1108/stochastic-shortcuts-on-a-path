import Std
namespace Study376

def lengthBound : Nat → Nat → Nat
| 0, _ => 0
| n+1,d => d+lengthBound n ((d+1)/2)

theorem residual (a b x : Nat) (first : a≤b+x) (second : a≤a-b+x)
    (small : b≤a) : (a+1)/2≤x := by omega

theorem terms : lengthBound 2 58=87 ∧ lengthBound 4 58=110 ∧
   lengthBound 5 58=114 ∧ lengthBound 6 58=116 ∧ lengthBound 2 56=84 := by decide

theorem shorten (s w : Nat) (l : 6≤s)
    (cut : lengthBound 6 58+(s-6)≤w) : s+110≤w := by
  rw [show lengthBound 6 58=116 by decide] at cut
  omega

theorem neighborhood (s w d : Nat) (a : 2≤s) (b : s≤5) (c : w≤111+s)
    (dim : s≤d+1) (one : 1≤d → 56+57≤w) (two : 2≤d → 84+57≤w)
    (lost : d<s → 56+58≤w) : False := by
  by_cases t : 2≤d
  · have := two t; omega
  · have := lost (by omega)
    have := one (by omega)
    omega

theorem mixed (a b : Nat) (high : 3≤a) (rest : 56≤b) (size : a+b≤58) :
    False := by omega

-- audit
#print axioms residual
#print axioms terms
#print axioms shorten
#print axioms neighborhood
#print axioms mixed
end Study376
