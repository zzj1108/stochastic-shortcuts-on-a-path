import Std
namespace Exception
theorem star (a b w : Nat) (sum : 33≤a+2*b)
  (cap : 15+a+3*b+w≤57) (children : 7*b≤w) : w≤9 ∧ b≤1 := by omega
theorem outside (n d : Nat) (size : n≤9) (deg : d≥4) (tree : 1+4*d≤n) : False := by omega
theorem leaves (u p c : Nat) (eq : u=33+p) (budget : 15+u+c=57) :
    33≤u ∧ u≤42 ∧ p+c=9 := by omega
theorem two (u v w : Nat) (mass : 12≤u+2*v) (budget : 3+4*u+13*v+w≤57) :
  (u=12 ∧ v=0 ∧ w≤6) ∨ (u=13 ∧ v=0 ∧ w≤2) ∨
  (u=10 ∧ v=1 ∧ w≤1) := by omega
theorem regular (n d : Nat) (low : 5≤d) (high : n≤30) (tree : 1+5*d≤n) :
 d=5 ∧ 26≤n := by omega
theorem trace26 (p q : Nat) (n : p+q=25) (t : p=q) : False := by omega
#print axioms star
#print axioms outside
#print axioms leaves
#print axioms two
#print axioms regular
#print axioms trace26
end Exception
