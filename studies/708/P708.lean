import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S708
theorem layers (r n q rest : Nat) (h : n=1+q+r+rest) :
    n-(r+1)=q+rest ∧ r+1+q ≤ n := by omega
theorem two (q rest : Nat) (h : q+rest=2) (p : q%2=0) :
    (q=0 ∧ rest=2) ∨ (q=2 ∧ rest=0) := by omega
theorem total (n r e high rem : Nat)
    (h : n*(n-r-1)=2*e+rem) (q : 8*high ≤ rem) :
    2*e+8*high ≤ n*(n-r-1) := by omega
#print axioms layers
#print axioms two
#print axioms total
end S708
