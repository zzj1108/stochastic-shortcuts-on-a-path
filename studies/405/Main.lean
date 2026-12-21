import Std
namespace Study405

theorem gap (d r c : Nat) 
    (a : 6*r≤d) (b : 6*c≤d)
    (unique : r≤7 → c≤7 → r=6 ∧ c=6 ∧ d=r*c) : d=36 ∨ 48≤d := by
  by_cases h : d<48
  · obtain ⟨u,v,w⟩ := unique (by omega) (by omega)
    left
    rw [w,u,v]
  · omega
theorem copies (p d : Nat) (h : d+2*p=86240)
    (g : d=0 ∨ d=36 ∨ 48≤d) : p=43120 ∨ p=43102 ∨ p≤43096 := by omega
theorem test (A B : Prop) (d : Nat) (g : A → B → d=0 ∨ d=36 ∨ 48≤d)
    (lo : 24≤d) (hi : d≤46) (ne : d≠36) : ¬(A ∧ B) := by
  rintro ⟨a,b⟩
  have := g a b
  omega
theorem singleEnd (r c : Nat) (a : 6*r≤24) (b : 4*c≤24)
    (f : 4≤r) (g : 6≤c) : r=4 ∧ c=6 := by omega

-- audit
#print axioms gap
#print axioms copies
#print axioms test
#print axioms singleEnd
end Study405
