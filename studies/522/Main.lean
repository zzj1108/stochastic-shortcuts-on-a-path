import Std
namespace Study522

def sq : List Int → Int
  | [] => 0
  | a::l => a*a + sq l
theorem negmass (l : List Int) : -l.sum ≤ sq l := by
  induction l with
  | nil => decide
  | cons a l ih =>
    have t : 0≤a*(a+1) := by
      by_cases p : 0≤a
      · exact Int.mul_nonneg p (by omega)
      · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    simp only [Int.mul_add,Int.mul_one] at t
    simp only [List.sum_cons,sq]
    omega
theorem claw (l : List Int) (h : l.sum= -220) :
    4000+4*66836-6*25893-500*(12+sq l) ≤ -14 := by
  have := negmass l
  omega
theorem edges (e : Nat)
    (h : 62500*(2*e) ≤ 125*110*26893+308*12836) : e≤2989 := by omega

-- audit
#print axioms negmass
#print axioms claw
#print axioms edges
end Study522
