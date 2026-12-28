import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S632
theorem cancel (p q r a b c : Bool) :
    ((p ^^ a ^^ b) ^^ (q ^^ b ^^ c) ^^ (r ^^ c ^^ a)) = (p ^^ q ^^ r) := by
  cases p <;> cases q <;> cases r <;> cases a <;> cases b <;> cases c <;> decide
theorem trim (m k n : Int) (a : k=3*m) (b : n=k-2*3) (t : m=56) :
    n=162 := by omega
theorem cycleSize (n : Nat) (h : 2≤n) :
    6≤3*n ∧ (3*n%6=0 ↔ n%2=0) ∧ (3*n≥12 ↔ n≥4) := by omega
theorem small (h t l : Int) (n : l≥2*t+4*h) (size : l=54) (u : h≥1) :
    t≤25 := by omega
theorem measure (k : Nat) (L : List Nat) (h : L.sum=k) :
    (L.map (fun a => 3*a)).sum=3*k := by
  subst k
  induction L with
  | nil => simp
  | cons a L ih => simp [ih,Nat.mul_add]
theorem allIncidence : 56*56*(3080-2*55)=9313920 ∧ 9313920%2=0 := by decide
theorem alternative (a b : Int) (h : (a+b)%2=0) : a%2=b%2 := by omega
theorem countBound (t z p : Int) (u : z≤162*t) (v : z≤1620*p) (a : 1≤z) :
    1≤p ∧ 1≤t := by omega
#print axioms cancel
#print axioms trim
#print axioms cycleSize
#print axioms small
#print axioms measure
#print axioms allIncidence
#print axioms alternative
#print axioms countBound
end S632
