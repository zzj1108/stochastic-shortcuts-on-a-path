import Std
namespace Study334
theorem outside (n r : Nat) (h : r+1≤n-1) : r+2≤n := by omega
theorem descent (n r : Nat) (u : 0<n) (h : r+1≤n-1) :
 n-1-(r+1)=n-r-2 ∧ n-1<n ∧ r+2≤n := by omega
theorem two (r : Nat) (h : r=6 ∨ r=9) (u : r≤8) : r=6 ∧ 8-r=2 := by omega
#print axioms outside
#print axioms descent
#print axioms two
end Study334
