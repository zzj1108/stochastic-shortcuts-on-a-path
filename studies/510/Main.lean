import Std
namespace Study510

theorem overlap (e c : Nat) (a : e+c=1) : 2*e+c≤2 := by omega
theorem pack (x t : Nat) (a : 2*t≤57) (b : 57*57≤x+2*t) : 3193≤x := by omega
theorem sign (x y : Int) (a : x≤56) (b : y≤56) (s : x+y=57) :
    0<x ∧ 0<y := by omega
theorem sides (a b : Nat) (s : a+b=57) (h : a≤b) : a≤28 ∧ 29≤b := by omega

-- audit
#print axioms overlap
#print axioms pack
#print axioms sign
#print axioms sides
end Study510
