import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S705
theorem chooseDistinct (n : Nat) (sets : Nat → Nat → Prop)
    (supply : ∀ i, i < n → ∀ used : List Nat, used.length ≤ i →
      ∃ x, sets i x ∧ x ∉ used) :
    ∃ a : List Nat, a.Nodup ∧ a.length=n ∧
      (∀ i, i < n → ∃ x, a[n-1-i]? = some x ∧ sets i x) := by
  induction n with
  | zero => exact ⟨[], by simp⟩
  | succ n ih =>
    obtain ⟨u,p,q,r⟩ := ih (fun i h => supply i (by omega))
    obtain ⟨x,v,k⟩ := supply n (by omega) u (by omega)
    refine ⟨x::u,List.nodup_cons.mpr ⟨k,p⟩, by simp [q], ?_⟩
    intro i h
    by_cases b : i=n
    · subst i; exact ⟨x,by simp,v⟩
    obtain ⟨y,s,t⟩ := r i (by omega)
    refine ⟨y,?_,t⟩
    rw [show n+1-1-i=(n-1-i)+1 by omega, List.getElem?_cons_succ]
    exact s
theorem omission (g w v : Nat) (a : 2*w < g) (p : g-w ≤ v) :
    w < v := by omega
#print axioms chooseDistinct
#print axioms omission
end S705
