import Std
namespace Study542

theorem fiber (s m n : Nat) (a : s=5 ∨ s=11) (b : m≤s) (c : n+m=s*s) :
    20≤n ∧ n≤121 := by
  rcases a with a|a <;> subst s <;> omega
theorem average (l : List Nat) (b : Nat) (h : l.sum < l.length*(b+1)) :
    ∃ x ∈ l, x≤b := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    by_cases ha : a≤b
    · exact ⟨a,by simp,ha⟩
    · simp only [List.sum_cons,List.length_cons,Nat.add_mul,Nat.one_mul] at h
      obtain ⟨x,u,v⟩ := ih (by omega)
      exact ⟨x,by simp [u],v⟩
theorem room : 5<11*1 ∧ 11<5*3 ∧ 11-1>4*2 := by decide

-- audit
#print axioms fiber
#print axioms average
#print axioms room
end Study542
