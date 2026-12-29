import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S735
theorem covar (i t c kc sc z : Int)
    (h : z = 3250*(56*i-t+sc)-57*57*sc)
    (e : 57*c-kc ≤ t) :
    z + 3250*56*(c-i) ≤ 3250*(kc-c)+sc := by omega
#print axioms covar
end S735
