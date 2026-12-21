import Std
namespace Study329
theorem cancel (x y : Bool) : ((x ^^ y) ^^ y)=x := by cases x <;> cases y <;> decide
theorem ends (b : Nat) (l : 7≤b) (u : b≤49) (m : b%3=1)
 (h : b≠7) (j : 56-b≠7) : 10≤b ∧ b≤46 := by omega
theorem allCases : 42+142+1=185 ∧ 185+1=186 := by decide
#print axioms cancel
#print axioms ends
#print axioms allCases
end Study329
