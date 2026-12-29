import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S836
theorem dense (B s f d y clean : Nat) (a : 1660 ≤ B)
    (b : s ≤ 6) (c : B ≤ f+2*s) (e : d+2*f=3600)
    (g : 1654 ≤ y) (h : y ≤ clean+116*s)
    (i : 46*clean ≤ 57*d) : False := by omega
#print axioms dense
end S836
