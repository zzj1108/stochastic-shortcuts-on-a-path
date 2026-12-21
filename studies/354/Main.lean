import Std
namespace Study354

-- An alternating form vanishing on all even pairs is a cut.
theorem cut {U : Type} (t : U → U → Bool) (r : U)
    (h : ∀ i j, (t i j ^^ t i r ^^ t r j) = false)
    (sym : ∀ j, t r j = t j r) (i j : U) :
    t i j = (t i r ^^ t j r) := by
  have z := h i j
  rw [sym] at z
  revert z
  cases t i j <;> cases t i r <;> cases t j r <;> decide

theorem propagate {U : Type} (a : U → U → Prop)
    (diam : ∀ i j, i=j ∨ a i j ∨ ∃ k, a i k ∧ a k j)
    (l : U → Bool) (h : ∀ i j, a i j → l i = l j) (i j : U) : l i=l j := by
  rcases diam i j with rfl|e|⟨k,f,g⟩
  · rfl
  · exact h i j e
  · exact (h i k f).trans (h k j g)

theorem restriction {V : Type} (q : V → V) (b t : V → V → Bool)
    (rule : ∀ x y, t x y = b (q x) (q y)) :
    (∀ x y, t x y=false) ↔
    (∀ u v, (∃ x, q x=u) → (∃ y, q y=v) → b u v=false) := by
  constructor
  · rintro h _ _ ⟨x,rfl⟩ ⟨y,rfl⟩
    rw [← rule]; exact h x y
  · intro h x y
    rw [rule]; exact h _ _ ⟨x,rfl⟩ ⟨y,rfl⟩

theorem sizes (a b : Nat) (dim : a+b=3249)
    (tr : 57+7*a=8*b) :
    a=1729 ∧ b=1520 ∧ b*(b-1)/2=1154440 := by
  have hb : b=1520 := by omega
  subst b
  exact ⟨by omega,rfl,by decide⟩

theorem jordan {V : Type} (q : V → V) (zero : V)
    (z : q zero=zero) (x : V) (h : q (q x) = q x) (k : q (q x)=zero) :
    q x=zero ∧ q (q (q x))=zero := by
  rw [k] at h
  exact ⟨h.symm,by rw [k,z]⟩

-- audit
#print axioms cut
#print axioms propagate
#print axioms restriction
#print axioms sizes
#print axioms jordan
end Study354
