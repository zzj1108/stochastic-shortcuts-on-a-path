import Std
namespace Study483

theorem test : ∀ h : Fin 58, (108*h.val)%55=0 → (3080+54*h.val)%56=0 → h.val=0 := by decide
theorem eliminate (b h j k : Nat) (a : 54*h=b) (c : 55*j+2*b=6160)
    (d : 56*k=3080+b) : b=0 ∧ h=0 ∧ j=112 ∧ k=55 := by
  have t : h<58 := by clear d; omega
  have w : (108*h)%55=0 := by
    have q : 108*h=55*(112-j) := by clear d; omega
    rw [q, Nat.mul_mod_right]
  have v : (3080+54*h)%56=0 := by rw [a, ←d, Nat.mul_mod_right]
  have zero : h=0 := test ⟨h,t⟩ w v
  subst h
  simp at a
  subst b
  omega
theorem matching (m n : Nat) (a : n+1=55) (b : m+2*n+2=112) : m=2 := by omega
theorem factors : 55*112=2*3080 ∧ 55*56=3080 := by decide

-- audit
#print axioms test
#print axioms eliminate
#print axioms matching
#print axioms factors
end Study483
