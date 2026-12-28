import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S641
def side (a b c : Nat) := ((a+b+c)%2=0 ∧ a≤1 ∧ b≤1 ∧ c≤1)
def ok (n : Nat) := decide (n=0 ∨ n=2)
theorem frequency (k : Nat) (h : k≤3) (p : k%2=0) (pos : 0<k) : k=2 := by omega
theorem duplicate (a b : Nat) (h : a≤2) (k : b≤2)
    (m : a%2=0 ∧ b%2=0) (u : a>0 ∧ b>0) : a=b := by omega
theorem triple (r : Nat) (h : 2*r=3*2) : r=3 := by omega
theorem missing (a b c : Nat) (ab : a+b=2) (bc : b+c=2) (ac : a+c=2) :
    a=1 ∧ b=1 ∧ c=1 := by omega
def free (E : Nat → Nat → Prop) := ∀ a b c, E a b → E b c → E c a → False
def diagonal (E : Nat → Nat → Prop) (w : Nat → Nat → Nat) (i j : Nat) :=
  E (w i i) (w j j) ∧ E (w i j) (w j i)
theorem forbidden (E : Nat → Nat → Prop) (w : Nat → Nat → Nat) (h : free E)
    (a : diagonal E w 0 1) (b : diagonal E w 1 2) (c : diagonal E w 2 0) : False :=
  h _ _ _ a.1 b.1 c.1
theorem total (m d : Nat) (a : 4*d≤3*m) (b : 3≤d) (c : m%2=0)
    (v : m=4 → d≥4) : 6≤m := by omega
theorem fourStar (m : Nat) (p : 6≤m) (h : m≤4) : False := by omega
theorem incidence (m s p : Nat) (x : m≥6*s) (y : m=10*p) (u : s≥57) : 35≤p := by omega
#print axioms frequency
#print axioms duplicate
#print axioms triple
#print axioms missing
#print axioms forbidden
#print axioms total
#print axioms fourStar
#print axioms incidence
end S641
