import Std
namespace Study344
abbrev F := Fin 4
def mul (a b : F) : F :=
  match a.val,b.val with
  | 0,_ | _,0 => 0
  | 1,_ => b
  | _,1 => a
  | 2,2 => 3
  | 3,3 => 2
  | _,_ => 1

def star (a : F) := mul a a

theorem anchorPair : ∀ u v w : F, u ≠ 0 →
    mul (mul w (star u)) (star (mul v (star u))) = mul w (star v) := by
  decide

theorem normDetect : ∀ u : F, u ≠ 0 ↔ mul u (star u) = 1 := by decide

theorem pivot {I : Type} (z : I → F) (h : ∃ i, z i ≠ 0) :
    ∃ i, mul (z i) (star (z i)) = 1 := by
  obtain ⟨i,hi⟩ := h
  exact ⟨i,(normDetect _).mp hi⟩

theorem afterDeletion (d r n : Nat) (rank : d ≤ r) (limit : r ≤ n-1)
    (full : d+1=n) : r=d := by omega

theorem preserving {I : Type} (a : I → Nat) (inside : I → Prop)
    (p : I) (least : ∀ j, ¬inside j → a p ≤ a j)
    (j : I) (distinct : a j ≠ a p) : inside j ∨ a p < a j := by
  by_cases h : inside j
  · exact Or.inl h
  · have := least j h
    omega

theorem census : 91+40+10+2=143 ∧
    30157+8495+274+109+4+1=39040 ∧ 143+39040=39183 := by decide
#print axioms anchorPair
#print axioms normDetect
#print axioms pivot
#print axioms afterDeletion
#print axioms preserving
#print axioms census
end Study344
