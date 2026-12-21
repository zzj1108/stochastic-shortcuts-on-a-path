import Std
namespace Study427

theorem overlap (both left right neither : Nat)
    (a : left+both=20) (b : right+both=20)
    (c : both+left+right+neither=30) : 10 ≤ both := by omega
theorem degree (d b : Nat) (a : d+4*b=54) (u : b≤12) : 6≤d ∧ d%4=2 := by omega
theorem place : 5*4=20 ∧ 5*6=30 ∧ 5*4*4=4*20 := by decide

-- audit
#print axioms overlap
#print axioms degree
#print axioms place
end Study427
