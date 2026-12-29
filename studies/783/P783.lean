import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S783
theorem constants :
    (6*185250-803*3250 : Int) = -1498250 ∧
    (6*289+111*7-803*3 : Int)=102 ∧
    1286*1286=1653796 ∧ 289+108=313+84 ∧
    185250+36*3250=302250 := by decide
theorem charges (m k S T : Int)
    (a : S+1653796*m+4964178*k=3346622500)
    (b : T+169*m+313*k=302250) :
    S+24*T=3353876500-1657852*m-4971690*k := by omega
#print axioms constants
#print axioms charges
end S783
