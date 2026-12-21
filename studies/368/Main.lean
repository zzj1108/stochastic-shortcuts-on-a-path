import Std
namespace Study368

theorem count (t m d tr : Nat) (eq : t+d=55*m+4*tr)
    (degrees : d%4=(2*m)%4) : t%4=m%4 := by omega

theorem bothWays (h a b : Nat) (s : a+2*b=h) (even : b%2=0) :
    a%4=h%4 := by omega

theorem cross (a b c d : Bool) :
    ((a ^^ c) && (b ^^ d)) = ((a && b) ^^ (c && d) ^^ (a && d) ^^ (c && b)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem induct {V : Type} (f g : List V → Bool) (p : V → List V → Bool)
    (z : f []=g []) (u : ∀ i s, f (i::s)=(f s ^^ p i s))
    (v : ∀ i s, g (i::s)=(g s ^^ p i s)) (s : List V) : f s=g s := by
  induction s with
  | nil => exact z
  | cons i s ih => rw [u,v,ih]

theorem parity (t h e f : Nat) (h0 : h%2=0)
    (m : t%4=(2*(e+f)+h)%4) : t%2=0 := by omega

-- audit
#print axioms count
#print axioms bothWays
#print axioms cross
#print axioms induct
#print axioms parity
end Study368
