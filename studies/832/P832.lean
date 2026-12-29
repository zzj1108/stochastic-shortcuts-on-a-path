import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S832
theorem dichotomy (B w b P m d L : Nat) (e : B%2=0)
    (s : 0 < B → B < 1660 → 30 ≤ w)
    (r : 2*B ≤ 2588 → B < 1660 → w ≤ 29)
    (a : B ≤ b) (u : B ≤ 30*P+m) (v : B=0 → 2229 ≤ b)
    (z : 30*P+d=b+L) :
    (B=0 ∨ 1296 ≤ B ∧ 1296 ≤ 30*P+m) ∧
    1296+L ≤ 30*P+d := by omega
#print axioms dichotomy
end S832
