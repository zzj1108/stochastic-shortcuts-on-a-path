import Std
namespace Study506

theorem across (s k i : Nat) (a : 2*i≤k) (b : 53≤s)
    (c : s+k≤70+i) : k≤34 := by omega
theorem lineSize (n : Nat) (h : 53≤n ∧ n≤55) : 54≤n+1 ∧ n+1≤56 := by omega
theorem spectrum (t : Int) (a : t= -8 ∨ t= -2 ∨ t= -1 ∨ t=0 ∨ t=7) :
    t*t+t≤56 := by
  rcases a with e|e|e|e|e <;> subst t <;> decide
theorem attained : ((-8:Int)*(-8)+(-8)=56) ∧ 7*7+7=56 := by decide

-- audit
#print axioms across
#print axioms lineSize
#print axioms spectrum
#print axioms attained
end Study506
