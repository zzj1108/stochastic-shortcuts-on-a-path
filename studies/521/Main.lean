import Std
namespace Study521

def sq : List Int → Int
  | [] => 0
  | a::l => a*a + sq l
theorem point (x : Int) : x ≤ x*x := by
  have h : 0 ≤ x*(x-1) := by
    by_cases p : 0≤x
    · by_cases q : x=0
      · simp [q]
      · exact Int.mul_nonneg p (by omega)
    · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  simp only [Int.mul_sub, Int.mul_one] at h
  omega
theorem mass (l : List Int) : l.sum ≤ sq l := by
  induction l with
  | nil => decide
  | cons a l ih =>
    simp only [List.sum_cons,sq]
    have := point a
    omega
theorem tests (l : List Int) (d : Int) (h : d≤ -1) :
    (l.sum=110 → 1000+66836+25893*d-500*sq l<0) ∧
    (l.sum=220 → 4000+2*66836+2*25893*d-500*sq l<0) := by
  have := mass l
  constructor <;> intro <;> omega
theorem binary (l : List Int) (a : Int) (h : 0 ≤ l.sum-sq l-a*a) :
    a=0 ∧ ∀ x ∈ l, x=0 ∨ x=1 := by
  have n := mass l
  have z : 0≤a*a := by
    by_cases u : 0≤a
    · exact Int.mul_nonneg u u
    · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  have e : a*a=0 := by omega
  refine ⟨(Int.mul_eq_zero.mp e).elim id id,?_⟩
  rw [e] at h
  induction l with
  | nil => simp
  | cons b l ih =>
    simp only [List.sum_cons,sq] at h n
    have p := point b
    have t := mass l
    intro x hx
    rcases List.mem_cons.mp hx with rfl|hx
    · have q : x*(x-1)=0 := by rw [Int.mul_sub,Int.mul_one]; omega
      rcases Int.mul_eq_zero.mp q with u|u <;> omega
    · exact ih (by omega) t x hx

-- audit
#print axioms point
#print axioms mass
#print axioms tests
#print axioms binary
end Study521
