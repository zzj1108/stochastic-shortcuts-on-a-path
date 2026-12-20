import Std
namespace Empty
theorem triangle (e k : Nat) (range : 30≤e ∧ e≤32) (cover : e+k=6*6) :
    (e=30 ∧ k=6) ∨ (e=31 ∧ k=5) ∨ (e=32 ∧ k=4) := by omega
theorem crowded (n e : Nat) (h : 7*n+1+e≤57) (low : 30≤e) : n≤3 := by omega
theorem contradiction (L m d : Nat) (bound : L≤241) (m0 : m≥30)
    (row : 8*m≤L+7*d) (pos : d>0)
    (first : m≠30 ∧ m≠31)
    (second : d≥3 → m≠32) (third : d≥4 → m≠33)
    (free : 57*(8*d)≤8*L) : False := by
  have a : 3≤d := by omega
  have := second a
  have b : 4≤d := by omega
  have := third b
  omega
theorem gap (P L : Nat) (total : P+L=400) (old : P=400 ∨ P≤165)
    (search : 235≤L → L≤241 → P>155 → False) : P=400 ∨ P≤158 := by
  by_cases x : 235≤L ∧ L≤241
  · exact (search x.1 x.2 (by omega)).elim
  omega
#print axioms triangle
#print axioms crowded
#print axioms contradiction
#print axioms gap
end Empty
