import Std
namespace Study317
theorem traceMod (k s : Int) (h : 0=k+5*s) : 5 ∣ k := by
 exact ⟨-s, by omega⟩
theorem orbitalRank (r : Nat) (h : 5*r≤55) : r+1≤12 := by omega
#print axioms traceMod
#print axioms orbitalRank
end Study317
