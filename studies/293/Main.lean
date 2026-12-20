import Std
namespace Five
theorem term (x : Nat) (h : x*(x-1)≤4) : x≤2 := by
 by_cases p : 3≤x
 · have := Nat.mul_le_mul p (show 2≤x-1 by omega); omega
 · omega
theorem doubles (ones twos : Nat) (a : ones+2*twos=57)
    (b : ones+4*twos=61) : twos=2 ∧ ones=53 := by omega
theorem choices (a b s : Int) (p : 0≤a) (q : a≤100)
    (h : 5*a=65+15*s) (j : 5*b=65+15*s) (r : s%5=1729%5) :
    a=b ∧ (a=10 ∨ a=25 ∨ a=40 ∨ a=55 ∨ a=70 ∨ a=85 ∨ a=100) := by omega
theorem ends (n k : Nat) (chords : n=2*80) (paths : 2*k=n) : k=80 := by omega
#print axioms term
#print axioms doubles
#print axioms choices
#print axioms ends
end Five
