import Std
namespace Study424

theorem align (a b c d : Int) (h : (a+d)%55 = (c+b)%55) :
    (a-b)%55=(c-d)%55 := by omega
theorem witness {X : Type} (f : X → Nat) (a b : X) (h : f a ≠ f b) (x : X) :
    f a ≠ f x ∨ f b ≠ f x := by
  by_cases q : f a = f x
  · exact Or.inr (fun t => h (q.trans t.symm))
  · exact Or.inl q
theorem groups (comm bad count : Nat) (a : comm+bad=5) (b : comm≤3)
    (c : count=55*bad) : 110 ≤ count ∧ (comm=0 → count=275) := by omega
theorem losses (k d : Nat) (h : k+d=55) (u : k≤11) : 44 ≤ d := by omega

-- audit
#print axioms align
#print axioms witness
#print axioms groups
#print axioms losses
end Study424
