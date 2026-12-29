import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S833
theorem localCost (p h c i : Nat) (x : h ≤ 1) (y : c=p+i) :
    p ≤ c+1-h := by omega
theorem stability (B r P d m E b L : Nat)
    (a : 1296 ≤ B) (c : 30*P+d=1296+r) (u : E+B ≤ 30*P+d)
    (v : B ≤ 30*P+m) (w : m ≤ d) (x : B ≤ b) (y : b+L=30*P+d) :
    E ≤ r ∧ d-m ≤ r ∧ L+(b-B) ≤ r ∧
    (r=0 → B=1296 ∧ d=m ∧ d%30=6 ∧ P ≤ 43) := by omega
#print axioms localCost
#print axioms stability
end S833
