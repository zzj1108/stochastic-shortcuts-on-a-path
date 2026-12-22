import Std
namespace Study471

def role (d : Nat) (near : Bool) := if d=2 then 0 else if d=5 then 1 else if near then 2 else 3
theorem roles : role 2 false=0 ∧ role 5 true=1 ∧ role 3 true=2 ∧ role 3 false=3 := by decide
theorem exactCount (n p t : Nat) (a : n+t=2662660000) (b : t=10*p) :
    n+10*p=2662660000 ∧ (n=2662660000 ↔ p=0) := by omega
theorem short (x y z : Nat) (a : x+y=15) (b : y=3*z) (c : z=3) : x=6 := by omega

-- audit
#print axioms roles
#print axioms exactCount
#print axioms short
end Study471
