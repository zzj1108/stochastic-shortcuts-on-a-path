import Std
namespace Study323
theorem pointwise (f : Nat) : 5*f ≤ f*f+6 := by
 by_cases h : f≤2
 · have e : f=0 ∨ f=1 ∨ f=2 := by omega
   rcases e with e|e|e <;> subst f <;> decide
 · have e := Nat.mul_le_mul_left (f-3) (show 2≤f by omega)
   rw [Nat.sub_mul, Nat.sub_mul] at e
   have hh := Nat.mul_le_mul_right f (show 3≤f by omega)
   omega
theorem conflict (sq w u : Nat) (a : 5*54≤sq+6*21)
 (b : w=4*54*54+12*sq) (c : u+32*54*16=56*16*16+w)
 (d : u≤2*32) : False := by omega
theorem eliminate (i : Nat) (a : 1≤i) (b : i≤9) (c : i≠1) (d : i≠2)
 (e : i≠6) (f : i≠7) : i=3 ∨ i=4 ∨ i=5 ∨ i=8 ∨ i=9 := by omega
#print axioms pointwise
#print axioms conflict
#print axioms eliminate
end Study323
