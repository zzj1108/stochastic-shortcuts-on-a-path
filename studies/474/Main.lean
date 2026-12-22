import Std
namespace Study474

theorem edge (p u v l r : Nat) (x : u+l=56*1540) (y : v+r=56*1540)
    (a : l=2*p) (b : r=2*p) : u+v+4*p=172480 := by omega
theorem vertex (p s q : Nat) (a : s=3*p) (b : 2*q+4*s=57*172480) :
    q+6*p=4915680 := by omega
theorem balance (p k u v : Nat) (a : u+v=k) (b : v+4*p=k) : u=4*p := by omega
theorem aggregate (p s q : Nat) (a : s=15*p) (b : 6*q+4*s=92625*172480) :
    q+10*p=2662660000 := by omega

-- audit
#print axioms edge
#print axioms vertex
#print axioms balance
#print axioms aggregate
end Study474
