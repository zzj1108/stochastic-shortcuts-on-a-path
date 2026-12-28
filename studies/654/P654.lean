import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S654
theorem unions (s a t c : Nat) (h : s ≤ a+t)
    (j : s ≤ a+c) : s-a ≤ c ∧ s-a ≤ t := by omega

theorem high (a p s c : Nat)
    (x : 123 ≤ s) (j : s ≤ a+c) (l : 8*c ≤ 10*p) :
    984 ≤ 10*p+8*a := by omega

theorem applyPrice (s a t p : Nat) (low : 57 ≤ s)
    (coverage : s ≤ a+t)
    (first : s ≤ 60 → 18*t ≤ 10*p)
    (second : s ≤ 122 → 16*t ≤ 10*p)
    (third : 8*t ≤ 10*p) :
    10*p+16*a ≥ 976 ∨ 10*p+18*a ≥ 1026 := by omega

theorem robust (s a t p : Nat) (low : 57 ≤ s)
    (coverage : s ≤ a+t)
    (first : s ≤ 60 → 18*t ≤ 10*p)
    (second : s ≤ 122 → 16*t ≤ 10*p)
    (third : 8*t ≤ 10*p) :
    10*p ≥ min (18*(57-a)) (16*(61-a)) := by omega

theorem positive (p a : Nat) (h : a ≤ 56)
    (j : 10*p ≥ min (18*(57-a)) (16*(61-a))) :
    p ≥ 2 := by omega

theorem exceptional (q s e r : Nat)
    (a : 4 ≤ q) (b : e*(56-r)+1+q ≤ s) :
    e*(56-r)+5 ≤ s := by omega

theorem combine (p a : Nat)
    (h : 102 ≤ p ∨ 10*p ≥ min (18*(57-a)) (16*(61-a))) :
    10*p ≥ min (18*(57-a)) (16*(61-a)) := by omega
#print axioms unions
#print axioms high
#print axioms applyPrice
#print axioms robust
#print axioms positive
#print axioms exceptional
#print axioms combine
end S654
