import Std
namespace Study305
theorem size (m k : Nat) (e : 56*k=8*m) : m=7*k := by omega
theorem traceGap (d : Int) (h : 29*(d*d)=48*48) : False := by omega
theorem components (c : Nat) (h : 14*c ≤ 56) : c ≤ 4 := by omega
#print axioms size
#print axioms traceGap
#print axioms components
end Study305
