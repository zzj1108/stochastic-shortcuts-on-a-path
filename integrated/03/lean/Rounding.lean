import Std
set_option autoImplicit false
namespace Midpoint
abbrev Edge := Nat × Nat
def Legal (n : Nat) (e : Edge) := e.1+2 ≤ e.2 ∧ e.2<n
def Cell (n : Nat) (s e : Edge) : Prop :=
  Legal n e ∧ s.1 ≤ e.1 ∧ e.1 ≤ s.1+1 ∧ s.2+3 ≤ e.2 ∧ e.2 ≤ s.2+4

theorem avoid (n : Nat) (s f g : Edge) (h : s.1 ≤ s.2) (b : s.2+5 ≤ n) :
    ∃ e, Cell n s e ∧ e ≠ f ∧ e ≠ g := by
  let a := (s.1, s.2+3)
  let c := (s.1+1, s.2+3)
  let d := (s.1+1, s.2+4)
  have ac : a ≠ c := by simp [a,c]
  have ad : a ≠ d := by simp [a,d]
  have cd : c ≠ d := by simp [c,d]
  have ha : Cell n s a := by unfold Cell Legal; dsimp [a]; omega
  have hc : Cell n s c := by unfold Cell Legal; dsimp [c]; omega
  have hd : Cell n s d := by unfold Cell Legal; dsimp [d]; omega
  by_cases af : a=f
  · subst f
    by_cases cg : c=g
    · exact ⟨d,hd,Ne.symm ad,by rw [← cg]; exact Ne.symm cd⟩
    exact ⟨c,hc,Ne.symm ac,cg⟩
  by_cases ag : a=g
  · subst g
    by_cases cf : c=f
    · exact ⟨d,hd,by rw [← cf]; exact Ne.symm cd,Ne.symm ad⟩
    exact ⟨c,hc,cf,Ne.symm ac⟩
  exact ⟨a,ha,af,ag⟩

theorem three (n : Nat) (s t u : Edge) (hs : s.1 ≤ s.2) (ht : t.1 ≤ t.2)
    (hu : u.1 ≤ u.2) (bs : s.2+5 ≤ n) (bt : t.2+5 ≤ n) (bu : u.2+5 ≤ n) :
    ∃ e f g, Cell n s e ∧ Cell n t f ∧ Cell n u g ∧ e ≠ f ∧ e ≠ g ∧ f ≠ g := by
  obtain ⟨e,he,_⟩ := avoid n s (0,0) (0,0) hs bs
  obtain ⟨f,hf,fe,_⟩ := avoid n t e e ht bt
  obtain ⟨g,hg,ge,gf⟩ := avoid n u e f hu bu
  exact ⟨e,f,g,he,hf,hg,Ne.symm fe,Ne.symm ge,Ne.symm gf⟩

-- x/q is a rational endpoint. l is any integer between floor(m*x/q)
-- and floor(m*x/q)+4. This is the error in units of 1/(2*n*q), n=m+5.
theorem error (m x q l : Nat) (hq : 0<q) (hx : x ≤ q)
    (lo : m*x/q ≤ l) (hi : l ≤ m*x/q + 4) :
    2*((m+5)*x) ≤ (2*l+1)*q+11*q ∧ (2*l+1)*q ≤ 2*((m+5)*x)+11*q := by
  have low := Nat.mul_le_mul_right q lo
  have high := Nat.mul_le_mul_right q hi
  have h := Nat.div_add_mod (m*x) q
  have r := Nat.mod_lt (m*x) hq
  rw [Nat.mul_comm q] at h
  rw [Nat.add_mul] at high
  simp only [Nat.add_mul, Nat.mul_assoc, Nat.one_mul]
  omega
#print axioms avoid
#print axioms three
#print axioms error
end Midpoint
