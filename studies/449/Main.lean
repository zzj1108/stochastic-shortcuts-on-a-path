import Std
namespace Study449

theorem remainder (x y : Nat) (a : 12*4+x+y=54) (b : 4≤x)
    (c : y=0 ∨ 4≤y) : x=6 ∧ y=0 := by omega
theorem tight (l : List Nat) (b : ∀ x ∈ l, x≤5) (h : l.sum=5*l.length) :
    ∀ x ∈ l, x=5 := by
  have cap : ∀ s : List Nat, (∀ x ∈ s, x≤5) → s.sum≤5*s.length := by
    intro s
    induction s with
    | nil => simp
    | cons a t ih =>
      intro ha
      have q := ih (fun x hx => ha x (by simp [hx]))
      have r := ha a (by simp)
      simp only [List.sum_cons,List.length_cons]
      omega
  induction l with
  | nil => simp
  | cons a t ih =>
    have v : ∀ x ∈ t, x≤5 := fun x hx => b x (by simp [hx])
    have q := cap t v
    have r := b a (by simp)
    simp only [List.sum_cons,List.length_cons] at h
    intro x hx
    rcases List.mem_cons.mp hx with u|u
    · omega
    · exact ih v (by omega) x u
theorem slots (d k m : Nat) (a : d+k=6) (b : m+20*k=4*30) :
    d≤6 ∧ m=20*d := by omega

-- audit
#print axioms remainder
#print axioms tight
#print axioms slots
end Study449
