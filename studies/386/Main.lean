import Std
namespace Study386

theorem pair {X Y : Type} (f g : X × Y → X × Y)
    (gf : ∀ p, g (f p) = p) (fg : ∀ p, f (g p) = p)
    (x x0 : X) (y y0 : Y) : f (x,y0)=(x0,y) ↔ g (x0,y)=(x,y0) := by
  constructor
  · intro h
    rw [←h,gf]
  · intro h
    rw [←h,fg]

theorem lengths : ∀ l : Fin 57, l.val≠0 → (3*l.val)%59≠0 := by decide

theorem closure {X : Type} (zero : X) (dbl : X → X)
    (inj : ∀ t, dbl t=zero → t=zero) (a b : X)
    (slope : dbl b=zero) (initial : b=zero → dbl a=zero) :
    a=zero ∧ b=zero := by
  exact ⟨inj _ (initial (inj _ slope)),inj _ slope⟩

def evenCycles : List Nat → Nat
  | [] => 0
  | a::l => (1-a%2)+evenCycles l

theorem parity (l : List Nat) : (l.sum+l.length)%2=evenCycles l%2 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.sum_cons,List.length_cons,evenCycles]
    omega

theorem ranks (a b c e : Nat) (ra : a+e=3024) (rb : b+c=3025)
    (p : (56+c)%2=e%2) : a%2=e%2 ∧ a%2≠b%2 := by omega

-- audit
#print axioms pair
#print axioms lengths
#print axioms closure
#print axioms parity
#print axioms ranks
end Study386
