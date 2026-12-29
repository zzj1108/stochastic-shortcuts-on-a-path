import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S702
theorem recover (a b c : Bool) (h : (a ^^ b ^^ c)=false) :
    ((a ^^ b) ^^ (a ^^ c)) = a := by
  cases a <;> cases b <;> cases c <;> simp_all
theorem uniqueWord (g w : Nat) (v : List Bool)
    (dist : v ≠ [] → g ≤ v.length) (outside : v.length ≤ w)
    (small : w < g) : v=[] := by
  cases v with
  | nil => rfl
  | cons x xs =>
    have u := dist (by simp)
    omega
theorem crossing (g w i l : Nat) (a : i ≤ w)
    (b : g ≤ i+l) : g-w ≤ l := by omega
#print axioms recover
#print axioms uniqueWord
#print axioms crossing
end S702
