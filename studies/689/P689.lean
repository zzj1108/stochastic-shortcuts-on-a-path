import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S689
def price (c : Nat) := (if c = 0 then 0 else 12) + 2*(c-4)
theorem basic (u c : Nat) (clean : c=0 → 4 ≤ u) :
    12 ≤ 3*u + price c := by
  unfold price
  split <;> omega
theorem high (r u c : Nat) (charge : r ≤ 3*u+c)
    (rich : 22 ≤ r) : 24 ≤ 3*u+price c := by
  unfold price
  split <;> omega
theorem total (a d surplus : Nat)
    (s : a ≤ d) (pay : surplus ≤ 6*(d-a)) :
    12*a+2*surplus ≤ 12*d := by omega
theorem sumCost (s j P d a surplus : Nat)
    (h : 12*(s+j) ≤ 30*P+12*a+2*surplus)
    (e : a ≤ d) (q : surplus ≤ 6*(d-a)) :
    4*(s+j) ≤ 10*P+4*d := by
  have r := total a d surplus e q
  omega
#print axioms basic
#print axioms high
#print axioms total
#print axioms sumCost
end S689
