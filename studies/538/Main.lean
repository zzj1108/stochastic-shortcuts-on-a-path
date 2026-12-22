import Std
namespace Study538

theorem negative (d z : Int) (h : d≤ -1) :
    (265≤z → 855+11275+2035*d-44*z<0) ∧
    (530≤z → 4*855+2*11275+2*2035*d-44*z<0) := by
  constructor <;> intro <;> omega
theorem caps (c : Int) :
    (-470≤2890-44*c → c≤76) ∧ (-470≤855-44*c → c≤30) := by omega
theorem compress (m : Int) (p : 2*(46-m)*m≤(m+4)*(80-2*m)) :
    m≤16 := by
  simp only [Int.add_mul,Int.sub_mul,Int.mul_sub,Int.mul_add,Int.mul_assoc,
    Int.mul_comm m 80, Int.mul_left_comm m 2] at p
  omega
theorem triple (m c : Int) (a : m≤16) (b : 90-m≤c) :
    3*470+6*(2890-44*c)<0 := by omega

-- audit
#print axioms negative
#print axioms caps
#print axioms compress
#print axioms triple
end Study538
