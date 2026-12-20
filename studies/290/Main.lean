import Std
namespace Square
theorem corners {X Y : Type} (i j k : X) (u v w : Y)
    (ij : i≠j) (uv : u≠v)
    (a : k=i ∨ w=u) (b : k=j ∨ w=v) :
    (k=i ∧ w=v) ∨ (k=j ∧ w=u) := by
  rcases a with a|a <;> rcases b with b|b
  · exact (ij (a.symm.trans b)).elim
  · exact Or.inl ⟨a,b⟩
  · exact Or.inr ⟨b,a⟩
  · exact (uv (a.symm.trans b)).elim
theorem mixed (q a b c : Nat) (x : a≤q+1) (y : b≤q+1) (z : c≤2) :
    a+b+c≤2*q+4 := by omega
theorem noRepeat (l : List Nat) (p : ∀ a ∈ l, 1≤a) (t : l.sum≤l.length) :
    ∀ a ∈ l, a=1 := by
  have low (s : List Nat) (h : ∀ a ∈ s, 1≤a) : s.length≤s.sum := by
    induction s with
    | nil => simp
    | cons a s ih =>
      have := ih (fun b hb => h b (by simp [hb]))
      have := h a (by simp)
      simp only [List.sum_cons,List.length_cons]; omega
  induction l with
  | nil => simp
  | cons a s ih =>
    have e : ∀ b ∈ s, 1≤b := fun b hb => p b (by simp [hb])
    have := low s e
    have := p a (by simp)
    simp only [List.sum_cons,List.length_cons] at t
    intro b hb
    rcases List.mem_cons.mp hb with rfl|k
    · omega
    · exact ih e (by omega) _ k
#print axioms corners
#print axioms mixed
#print axioms noRepeat
end Square
