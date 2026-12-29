import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S834
theorem large : ∀ i : Fin 1626, let u := i.val
    62 ≤ u → 3*3389+u*u < 226*u ∨ 65*3389+u*u < 3250*u := by decide +kernel
theorem partitionCounts (a b Q I : Nat) (x : 3*a+4*b=60)
    (y : I=60+2*a) (z : Q+I=57*60) :
    a%4=0 ∧ 3320 ≤ Q ∧ Q+2*a=3360 := by omega
#print axioms large
#print axioms partitionCounts
end S834
