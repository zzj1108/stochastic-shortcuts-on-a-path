import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S634
theorem column (s x y : Bool) (p : (s ^^ x)=false) (q : (s ^^ y)=false) : x=y := by
  cases s <;> cases x <;> cases y <;> simp_all
theorem edge (d e v : Bool) : (d ^^ v) ^^ (e ^^ v) ^^ v = v ^^ d ^^ e := by
  cases d <;> cases e <;> cases v <;> decide
theorem degree (d ad t : Int) (x : (d-57*t-57*d-ad)%2=0) : (ad-t)%2=0 := by omega
theorem constant (d ad t : Int) (x : (ad-t)%2=0) :
    (d-57*t-57*d-ad)%2=0 := by omega
theorem cancel (a b c : Bool) (h : b=c) : (a ^^ b ^^ c)=a := by
  subst b
  cases a <;> cases c <;> decide
theorem dims (m n r k : Int) (a : m=92625) (b : n=5187000)
    (c : k=1520+1) (d : r+k=m) : r=91104 ∧ n-r=5095896 := by omega
theorem selfOrthogonal : 2*91104≤5187000 := by decide
theorem boundary (d t e : Int) (x : (d-t*57-57*e-t)%2=0) :
    (d-e)%2=0 := by omega
theorem quotient : 5095896-91104=5004792 := by decide
#print axioms column
#print axioms edge
#print axioms degree
#print axioms constant
#print axioms cancel
#print axioms dims
#print axioms selfOrthogonal
#print axioms boundary
#print axioms quotient
end S634
