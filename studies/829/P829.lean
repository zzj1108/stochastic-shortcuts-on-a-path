import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S829
theorem exterior (L w g e S Z F R J : Nat)
    (a : L+J+w ≤ w*w) (b : 10*g ≤ J+25*w)
    (c : 23*e ≤ 2*Z+L) (d : 25*e ≤ 2*F+L)
    (h : g+F ≤ S) (i : S+e+Z ≤ R) (j : 62*w ≤ S+g+e) :
    L+10*g ≤ w*w+24*w ∧ 25*e+g ≤ R+L ∧
    23*e+124*w ≤ 2*R+2*g+L := by omega
#print axioms exterior
end S829
