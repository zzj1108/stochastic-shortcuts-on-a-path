import Std
namespace Study484

theorem entry (s t c b i : Int) (a : 55-s-t=c+54*b-55*i) :
    s+t=55+55*i-54*b-c := by omega
theorem codegree (s t c : Nat) (a : s+t+c+54=55) : c≤1 := by omega
theorem noTriangle (x y z n : Nat) (a : x≤1 ∧ y≤1 ∧ z≤1)
    (b : 3*55≤n+x+y+z) (c : n≤112) : False := by omega

-- audit
#print axioms entry
#print axioms codegree
#print axioms noTriangle
end Study484
