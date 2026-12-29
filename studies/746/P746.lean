import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S746
theorem combine (I h u g J T A P m B : Nat)
    (a : I+h+58*u ≤ u*u) (b : A+J+T ≤ 10*(P+m))
    (c : h ≤ 3*T+m) (d : 10*B+9024*g ≤ 10*h+3*I+84*u+30*J+10*m) :
    10*B+9024*g+90*u+30*A+9*T ≤ 3*(u*u)+300*(P+m)+17*m := by omega
#print axioms combine
end S746
