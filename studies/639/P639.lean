import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S639
theorem homogeneous (u v w x y : Bool) (h : u=(v ^^ w))
    (a : x=v) (b : y=w) : (u ^^ x ^^ y)=false := by
  subst x y u
  cases v <;> cases w <;> decide
theorem distance (s : Int) (h : 1+57≤s) (small : s≤56) : False := by omega
theorem connect (s k : Int) (a : s≤56) (p : 1+56≤s+k) : 0<k := by omega
theorem boundary (s q r : Int) (x : s≤56) (y : q+r≤s-1) :
    s-1+56*r<56*(57-q) := by omega
theorem uniqueness (s : Int) (h : s≤56) : s-1<57 := by omega
theorem edge (a b p q : Int) (u : p=1 ∨ p= -1) (v : q=1 ∨ q= -1)
    (e : p*b=a*q) : p*a=q*b := by
  rcases u with h|h <;> rcases v with k|k <;> subst p q <;> simp_all <;> omega
theorem skew (x y z : Int) (a : x= -y) (b : y= -z) (c : z= -x) :
    x=0 ∧ y=0 ∧ z=0 := by omega
theorem propagate (r s h : Int) (m : r=h) (k : s=r) : s=h := k.trans m
theorem clear (x s : Int) (a : s=1 ∨ s= -1) (b : s*x=0) : x=0 := by
  rcases Int.mul_eq_zero.mp b with h|h <;> omega
theorem limit (s m : Int) (h : 57≤s) (b : s≤2*m) : 29≤m := by omega
theorem positive (s a p : Int) (u : 57≤s) (v : s≤a+10*p) (w : a≤56) : 0<p := by omega
#print axioms homogeneous
#print axioms distance
#print axioms connect
#print axioms boundary
#print axioms uniqueness
#print axioms edge
#print axioms skew
#print axioms propagate
#print axioms clear
#print axioms limit
#print axioms positive
end S639
