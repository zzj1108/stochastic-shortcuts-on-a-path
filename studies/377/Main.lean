import Std
namespace Study377

theorem annihilator {V U : Type} (K : V → V) (R : V → U) (z : V) (o : U)
    (add : V → V → V) (P : U → V)
    (lin : ∀ x y, K (add x y)=add (K x) (K y))
    (unit : ∀ u, add z u=u) (orth : ∀ y, R (K (P y))=o)
    (x : V) (u : U) (a : K x=z) : R (K (add x (P u)))=o := by
  rw [lin,a,unit,orth]

theorem light (w h : Nat) (n : 87≤w) (c : 2*w+8*h≤538) :
    h≤45 ∧ 13≤58-h := by omega

theorem short (s a : Nat) (b : s≤5) (c : a≤8*(s+1)) (d : a=0 ∨ 58≤a) :
    a=0 := by omega

theorem evaluation {V I : Type} (phi : I → V) (F : V → I → Bool)
    (M : I → I → Bool) (x : I) (u : V → Bool)
    (col : ∀ i, M x i=F (phi i) x) (dual : ∀ v, F v x=u v) (i : I) :
    M x i=u (phi i) := by rw [col,dual]

theorem touched (h t w : Nat) (b : h≤45) (n : 87≤w)
    (count : 2*w+8*h+t*(48-h)≤538)
    (part : t≤h) (miss : t<h → 10≤t) : h=t ∧ h≤9 := by
  have l : t≤9 := by
    by_cases k : 10≤t
    · have := Nat.mul_le_mul_right (48-h) k
      omega
    · omega
  have p : ¬ t<h := fun x => (by have := miss x; omega)
  omega

-- audit
#print axioms annihilator
#print axioms light
#print axioms short
#print axioms evaluation
#print axioms touched
end Study377
