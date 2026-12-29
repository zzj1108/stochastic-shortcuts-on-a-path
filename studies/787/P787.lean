import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S787
theorem restore (k r h a J S T : Int) (p : 0 ≤ h)
    (e : 2*k+h+a=1520) (w : 2800*(r-h)+3024*a ≤ J)
    (z : S+24*T=J+6241*h) :
    2800*r+3024*(1520-2*k)+417*h ≤ S+24*T ∧
    2800*r+3024*(1520-2*k) ≤ S+24*T := by omega
#print axioms restore
end S787
