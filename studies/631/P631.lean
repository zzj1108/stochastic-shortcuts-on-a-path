import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S631
theorem scalar (u v w : Bool) :
    ((u ^^ v) ^^ (w ^^ u) ^^ (v ^^ w)) = false := by
  cases u <;> cases v <;> cases w <;> decide
theorem privateArms (j k g : Int) (tot : j+k=55) (shared : k=1)
    (six : g=6*j) : j=54 ∧ g=324 := by omega
theorem counts : 324*114=36936 ∧ 550*330=181500 ∧ 540*6=3240 ∧
    162*2=324 ∧ 30*54=1620 ∧ 330*550=2*90750 := by decide
theorem localP (v r e c : Int) (a : r≤330*(c+v)) (b : e≤6*v)
    : r-330*c≤330*v ∧ e≤6*v := by omega
theorem zero (w r s p : Int) (a : w≤181500*p) (b : r≤550*p)
    (c : s≤3240*p) (t : 0<w ∨ 0<r ∨ 0<s) : 1≤p := by omega
theorem combine (p a b z w : Int) (x : a≤3240*p)
    (y : b≤178260*p) (u : z≤550*p) (v : w≤4*p) :
    a+b≤181500*p ∧ z≤550*p ∧ w≤4*p := by omega
theorem dcost (a b d : Int) (h : a≤324*d) (v : b≤36612*d) : a+b≤36936*d := by omega
theorem evenWeight (a b n : Int) (h : a+b=2*n) : a%2=b%2 := by omega
#print axioms scalar
#print axioms privateArms
#print axioms counts
#print axioms localP
#print axioms zero
#print axioms combine
#print axioms dcost
#print axioms evenWeight
end S631
