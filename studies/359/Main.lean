import Std
namespace Study359

theorem elimination {V U W : Type} (X : V → U) (L : U → V) (B : W → V)
    (add : V → V → V) (merge : U → U → U)
    (linear : ∀ v w, X (add v w) = merge (X v) (X w))
    (cancel : ∀ a b c, merge a b = c ↔ b = merge c a) (c : U) :
    (∃ p b, p = add (L c) (B b) ∧ X p = c) ↔
    (∃ b, X (B b) = merge c (X (L c))) := by
  constructor
  · rintro ⟨p,b,rfl,h⟩
    rw [linear, cancel] at h
    exact ⟨b,h⟩
  · rintro ⟨b,h⟩
    exact ⟨_,b,rfl,by rw [linear,cancel]; exact h⟩

theorem pairing {V U W : Type} (F : U → W → V) (X : V → U) (Y : V → W)
    (vv : V → V → Bool) (uu : U → U → Bool) (ww : W → W → Bool)
    (adj : ∀ c b v, vv (F c b) v = xor (uu c (X v)) (ww b (Y v)))
    (c d : U) (b : W) (v : V) (h : X v=d) (k : ww b (Y v)=false) :
    vv (F c b) v = uu c d := by rw [adj,h,k]; simp

theorem rowConstant (c a b t : Bool) :
    xor (xor (xor c a) b) (xor (xor a t) (xor b t)) = c := by
  cases c <;> cases a <;> cases b <;> cases t <;> decide

theorem dimension (r d : Nat) (a : 45170 ≤ r) (b : r ≤ 89375)
    (c : d+r = 89376) : 1 ≤ d ∧ d ≤ 44206 ∧ (d=1 ↔ r=89375) := by omega

-- audit
#print axioms elimination
#print axioms pairing
#print axioms rowConstant
#print axioms dimension
end Study359
