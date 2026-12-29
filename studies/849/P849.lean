import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S849
theorem combine (u N : Nat) (a : u < 165 → 142 ≤ N)
    (b : 165 ≤ u → u ≤ 259 → 142 ≤ N)
    (c : 260 ≤ u → u ≤ 286 → 1515 ≤ 10*N ∨ 143 ≤ N)
    (d : 287 ≤ u → u ≤ 318 → 4*u+275 ≤ 10*N)
    (e : 319 ≤ u → 142 ≤ N) : 142 ≤ N := by omega
theorem few (P d m B : Nat) (x : m%2=0) (y : m ≤ d) (z : d ≤ 5)
    (a : B=0 → 2266 ≤ 5*P+2*d)
    (b : 0 < B → m ≤ 4 → 142 ≤ P+m) :
    138 ≤ P ∧ (d=0 → 142 ≤ P) ∧ (B=0 → 452 ≤ P) := by omega
#print axioms combine
#print axioms few
end S849
