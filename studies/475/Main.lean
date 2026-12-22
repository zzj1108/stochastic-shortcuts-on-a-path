import Std
namespace Study475

theorem path (r p q v : Int) (a : q=r+v) (b : v+p=1540) :
    3080-q=1540+p-r := by omega
theorem rowSum (s r p k : Int) (a : s=56*1540+k-r) (b : k=2*p) (c : s=4*p) :
    r=86240-2*p := by omega
theorem absolute (u v a : Nat) (h : a=u-v+(v-u)) : a≤u+v ∧ u≤a+v := by omega
theorem discrepancy (w z p e : Nat) (a : z=e+10*p)
    (b : w≤6*(z+e)) (c : 6*z≤w+6*e) : 60*p≤w ∧ w+60*p≤12*z := by omega

-- audit
#print axioms path
#print axioms rowSum
#print axioms absolute
#print axioms discrepancy
end Study475
