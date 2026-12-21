import Std
namespace Study460

theorem quiet (a d : Nat) (h : 7*a≤55+d) (l : 55≤a+d) (v : d%5=0) :
    45≤d := by omega
theorem mass (U n g : Nat) (h : U≤53*n) (s : 2*n≤12*g) : U≤318*g := by omega
theorem bounds (P H S U Q D g : Nat)
    (tot : D+6300*H=144*P) (inc : 55*S+U=12*P)
    (sl : 1325*S+1060*Q+26*U≤53*D) (test : 3*S≤3*Q+5*U) (defect : U≤318*g) :
    1547070*H≤34021*P ∧ 11018700*H≤234684*P+18721614*g := by
  have a : 2915*D≥15900*P+105*U+58300*Q := by omega
  have b : 36*P≤165*Q+278*U := by omega
  have c : 14734*D≥6703*12*P := by omega
  have e : 11018700*H≤234684*P+58873*U := by omega
  omega
theorem cap (P H g : Nat) (bal : P+g=266266000)
    (x : 1547070*H≤34021*P) (y : 11018700*H≤234684*P+18721614*g) :
    H≤5852966 ∧ (H=5852966 → 266157612≤P ∧ P≤266157614) ∧
    (266257989≤P → H≤5684560) ∧ (5000000≤H → 227369860≤P) := by omega
theorem threshold (H : Nat) :
    (34021*266257988<1547070*H ↔ 5855174≤H) := by omega

-- audit
#print axioms quiet
#print axioms mass
#print axioms bounds
#print axioms cap
#print axioms threshold
end Study460
