import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S686
def flag (l : Nat) := if l=0 then 0 else 1
theorem localCost (l n t E clipSum : Nat)
    (total : 2*t=E+clipSum) (lo : l+2*n ≤ clipSum)
    (pay : E>0 → l+2*n+1 ≤ clipSum) :
    n+flag l ≤ t ∧ E ≤ 2*(t-n-flag l) ∧
    l ≤ 2*flag l+2*(t-n-flag l) := by
  unfold flag
  split <;> omega
theorem point (l n r e u : Nat)
    (one : l ≤ 2*flag l+2*u)
    (charge : r ≤ 2*l+3*n+e)
    (active : 1 ≤ flag l+n) :
    r-4 ≤ 4*u+3*(flag l+n-1)+e := by
  unfold flag at *
  by_cases h : l = 0 <;> simp [h] at * <;> omega
theorem sumCost (b s gaps localSlack excess total : Nat)
    (a : b=s+gaps+localSlack)
    (c : excess ≤ 2*localSlack)
    (t : total ≤ 4*localSlack+3*gaps+excess) :
    total ≤ 6*(b-s) := by omega
theorem high (r k h b s : Nat) (a : h*(k-3) ≤ r) (c : r ≤ 6*(b-s)) :
    h*(k-3) ≤ 6*(b-s) := by omega
#print axioms localCost
#print axioms point
#print axioms sumCost
#print axioms high
end S686
