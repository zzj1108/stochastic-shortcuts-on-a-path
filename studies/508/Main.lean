import Std
namespace Study508

theorem neighbors (a b : Nat) (s : 2+a=57+b) : 55≤a := by omega
theorem sumImpossible (x y z : Int) (a : x=57) (b : y=57) (c : z=57)
    (h : x+y=z) : False := by omega
theorem projection (t : Int) (a : t=0 ∨ t=1) : (4*t-2)^2=4 := by
  rcases a with e|e <;> subst t <;> decide
theorem dimension (r : Nat) (a : 110≤r*(r-1)) : 11≤r := by
  apply Classical.byContradiction
  intro h
  have b := Nat.mul_le_mul (show r≤10 by omega) (show r-1≤9 by omega)
  omega

-- audit
#print axioms neighbors
#print axioms sumImpossible
#print axioms projection
#print axioms dimension
end Study508
