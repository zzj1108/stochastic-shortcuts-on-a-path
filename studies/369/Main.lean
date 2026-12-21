import Std
namespace Study369

theorem cover (s localCount : Nat) (l : localCount≥1)
    (covered : 56≤3*(s-localCount)) : 19≤s-localCount ∧ 20≤s := by omega

theorem faces (a b c d e f : Bool) :
    ((a ^^ b ^^ c) ^^ (a ^^ d ^^ e) ^^ (b ^^ d ^^ f) ^^ (c ^^ e ^^ f))=false := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide

theorem joint (s : Nat) (small : s≤19) (globalZero localZero : Prop)
    (lift : localZero → globalZero)
    (outside : globalZero → ¬ localZero → ∃ k, 1≤k ∧ 56≤3*(s-k)) :
    globalZero ↔ localZero := by
  refine ⟨?_,lift⟩
  intro g
  apply Classical.byContradiction
  intro u
  obtain ⟨k,v,w⟩ := outside g u
  have := cover s k v w
  omega

theorem moments : 3250*(57*56*55/6)=2*47547500 ∧ 47547500=2*23773750 := by decide

-- audit
#print axioms cover
#print axioms faces
#print axioms joint
#print axioms moments
end Study369
