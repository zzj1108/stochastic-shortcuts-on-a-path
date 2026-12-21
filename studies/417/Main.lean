import Std
namespace Study417

theorem oneWay (N d m h y k : Nat) (a : 9 ≤ d)
    (b : 1 + 7*d + m + 2*h ≤ N) (c : 8 ≤ m+h+y) (i : y ≤ k) :
    72+h ≤ N+k := by omega

theorem reciprocal (N h k : Nat) (a : 72+h ≤ N+k) (b : 72+k ≤ N+h) :
    72 ≤ N ∧ (N = 72 → h = k) := by omega

theorem equality (d m h y : Nat) (a : 9 ≤ d)
    (b : 1 + 7*d + m + 2*h ≤ 72) (c : 8 ≤ m+h+y) (i : y ≤ h) :
    d = 9 ∧ m + 2*h = 8 ∧ y = h := by omega

theorem extra (d m h y k : Nat) (a : 9 ≤ d)
    (b : 1 + 7*d + m + 2*h + k ≤ 72) (c : 8 ≤ m+h+y) (i : y ≤ h) :
    k = 0 := by omega

-- audit
#print axioms oneWay
#print axioms reciprocal
#print axioms equality
#print axioms extra
end Study417
