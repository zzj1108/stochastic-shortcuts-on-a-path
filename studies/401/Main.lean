import Std
namespace Study401

theorem unique {I B : Type} (P : I → I → B → B) (Q R : B → B → I → I)
    (f : ∀ i j a b, P i j a=b ↔ Q a b i=j)
    (g : ∀ i j a b, P i j a=b ↔ R a b i=j)
    (a b : B) (i : I) : Q a b i=R a b i :=
  (f _ _ _ _).mp ((g _ _ _ _).mpr rfl)

theorem reverse {I B : Type} (P : I → I → B → B) (Q : B → B → I → I)
    (f : ∀ i j a b, P i j a=b ↔ Q a b i=j)
    (rev : ∀ i j a b, P i j a=b → P j i b=a)
    (i : I) (a b : B) : Q b a (Q a b i)=i :=
  (f _ _ _ _).mp (rev _ _ _ _ ((f _ _ _ _).mpr rfl))

theorem products {X : Type} (sgn : X → Bool) (L : List X)
    (h : ∀ x ∈ L, sgn x=false) :
    L.foldr (fun x y => sgn x ^^ y) false=false := by
  induction L with
  | nil => rfl
  | cons a l ih =>
    have g := ih (fun x hx => h x (by simp [hx]))
    simp [h a (by simp),g]

theorem sizes : 2+2*56+56*56=3250 ∧ 56*55/2=1540 := by decide

-- audit
#print axioms unique
#print axioms reverse
#print axioms products
#print axioms sizes
end Study401
