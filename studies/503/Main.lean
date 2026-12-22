import Std
namespace Study503

def sq : List Int → Int
  | [] => 0
  | a::l => a*a+sq l
theorem point (a : Int) : 0≤a*a+a := by
  have h : 0≤a*(a+1) := by
    by_cases p : 0≤a
    · exact Int.mul_nonneg p (by omega)
    · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  simpa [Int.mul_add] using h
theorem bound (l : List Int) : -l.sum≤sq l := by
  induction l with
  | nil => decide
  | cons x l ih =>
    simp only [List.sum_cons, sq]
    have h := point x
    omega
theorem star (l : List Int) (s : l.sum= -489)
    (h : 0≤2370*9+68373*5-20016*8-400*(20+sq l)) : False := by
  have k := bound l
  omega

-- audit
#print axioms point
#print axioms bound
#print axioms star
end Study503
