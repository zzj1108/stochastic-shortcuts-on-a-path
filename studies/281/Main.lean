import Std
namespace Parallel
variable {R P E : Type}
def par (hit : R → R → Prop) (a b : R) := a = b ∨ ¬ hit a b
theorem trans (hit : R → R → Prop)
    (same : ∀ a b, ¬ hit a b → ∀ c, c ≠ a → c ≠ b → (hit a c ↔ hit b c))
    {a b c : R} (ab : par hit a b) (bc : par hit b c) : par hit a c := by
  rcases ab with rfl|h
  · exact bc
  rcases bc with rfl|k
  · exact Or.inr h
  by_cases eq : c = a
  · exact Or.inl eq.symm
  by_cases j : c = b
  · subst c; exact Or.inr h
  exact Or.inr (fun f => k ((same a b h c eq j).mp f))
theorem endpoints (row : R → P → Prop) (endpt : R → E)
    (inside : P → Prop) (selected : E → Prop) (a : R)
    (chosen : selected (endpt a)) (only : ∀ p, inside p → row a p)
    (meet : ∀ b, selected (endpt b) ∨ ∃ p, row b p ∧ inside p)
    (b : R) (h : a=b ∨ ¬ ∃ p, row a p ∧ row b p) : selected (endpt b) := by
  rcases h with rfl | dis
  · exact chosen
  rcases meet b with yes | ⟨p,hp,hi⟩
  · exact yes
  exact (dis ⟨p,only p hi,hp⟩).elim
theorem capacity (counts : List Nat) (k : Nat) (bound : ∀ n ∈ counts, n ≤ k) :
    counts.sum ≤ counts.length*k := by
  induction counts with
  | nil => simp
  | cons a l ih =>
    simp only [List.length_cons,List.sum_cons,Nat.add_mul, Nat.one_mul]
    have := ih (fun n hn => bound n (by simp [hn]))
    have := bound a (by simp)
    omega
theorem exclude (counts : List Nat) (classes : counts.length=7)
    (b : ∀ n ∈ counts, n ≤ 8) (total : counts.sum+36=165) : False := by
  have h := capacity counts 8 b
  rw [classes] at h
  omega
#print axioms trans
#print axioms endpoints
#print axioms capacity
#print axioms exclude
end Parallel
