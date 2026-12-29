import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S784
theorem cap (m k r U S : Int)
    (a : r+m+3*k=3250) (h : r ≤ 1230)
    (b : U= -1498250+1286*m-102*k)
    (c : S+1653796*m+4964178*k=3346622500)
    (p : 0 ≤ S+120*U+3600*r) : k ≤ 297 := by omega
#print axioms cap
end S784
