import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S804
theorem restore (x i r : Nat) (a : r%2=(x+i)%2) :
    (i+r)%2=x%2 := by omega
theorem apex (q f r : Nat) (a : q%2=0) (b : r%2=(q+2*f)%2) :
    r%2=0 := by omega
theorem count : 3250=10+10*(57-3)+2700 := by decide
theorem optimal (c i r t : Nat) (a : c ≤ i+r) (b : i+r ≤ t)
    (h : t ≤ c) : c=t ∧ i+r=c := by omega
#print axioms restore
#print axioms apex
#print axioms count
#print axioms optimal
end S804
