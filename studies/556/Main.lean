import Std
namespace Study556

theorem eliminate (u v w i j k : Nat) (h : w=k)
    (p : 2*v+2*w=2*j+2*k) (q : v+3*u=i) :
    j=v ∧ i=j+3*u ∧ i+j+k=2*v+3*u+w := by omega
theorem nearBound (u v w i j k a : Nat) (h : w=k)
    (p : 2*v+2*w=2*j+2*k) (q : v+3*u=i)
    (s : 8250*a≤v) (t : w=2750*a) :
    19250*a≤i+j+k ∧ (i+j+k=19250*a → u=0 ∧ v=8250*a) := by omega

-- audit
#print axioms eliminate
#print axioms nearBound
end Study556
