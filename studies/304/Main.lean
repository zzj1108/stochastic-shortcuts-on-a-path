import Std
namespace Study304
theorem residue (x : Nat) (a : 6*42 ≤ x) (b : x ≤ 6*49)
 (h : 49 ∣ x) : x=294 := by omega
theorem obstruction (f : Nat → Nat) (h : ∀ i, 252 ≤ f i ∧ f i ≤ 294 ∧ 49 ∣ f i)
 (s : ((List.range 56).map f).sum = 6*49*49) : False := by
 have e : f = fun _ => 294 := funext fun i => residue _ (h i).1 (h i).2.1 (h i).2.2
 rw [e] at s
 exact (by decide : ((List.range 56).map fun _ => 294).sum ≠ 6*49*49) s
#print axioms residue
#print axioms obstruction
end Study304
