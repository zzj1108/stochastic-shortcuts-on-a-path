import Std
namespace Study493

theorem constantFamily {I A : Type} (f g : I → A) (op : A → A → A) (v : A)
    (third : ∀ i j : I, ∃ k, i≠k ∧ j≠k)
    (cancel : ∀ x y z, op x z=op y z → x=y)
    (h : ∀ i j, i≠j → op (f i) (g j)=v) : ∀ i j, f i=f j := by
  intro i j
  obtain ⟨k, a, b⟩ := third i j
  exact cancel _ _ (g k) ((h i k a).trans (h j k b).symm)
theorem generate (c a b x y h s : Int) (n : s=c-a-b-x-y-h) :
    s+(a+y+h)=c-b-x := by omega
theorem rankCount : 55+55+54+1=165 := by decide

-- audit
#print axioms constantFamily
#print axioms generate
#print axioms rankCount
end Study493
