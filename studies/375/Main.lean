import Std
namespace Study375

theorem one (k q h d e : Nat) (kn : k≤57) (d1 : 2≤d) (en : e≤24)
    (l : 19*q≤27*k+e) (s : 2*q+1=k+27*h+d)
    (c : 28*h+d+h+1≤k+h*(h+1)) (p : k+26≤e+q) : False := by
  have t : h=0 ∨ h=1 ∨ h=2 ∨ h=3 := by omega
  rcases t with a|a|a|a <;> subst h <;> simp_all <;> omega

theorem two (k q e : Nat) (kn : k≤57) (en : e≤24)
    (l : 19*q≤27*k+e) (p : k+52≤e+q) : False := by omega

theorem pure (k q h : Nat) (kp : 2≤k) (kn : k≤57)
    (l : 19*q≤27*k+24) (s : 2*q=k+27*h) (c : 29*h≤k+h*(h-1)) :
    h≤2 ∧ 27*h+2≤k ∧ (h=2 → k=56) := by
  have t : h=0 ∨ h=1 ∨ h=2 ∨ h=3 := by omega
  rcases t with a|a|a|a <;> subst h <;> simp_all <;> omega

theorem budget (m r q t : Nat) (rank : 4≤r) (l : 27*m+r≤t)
    (e : 19*q≤t) (v : t≤3020) : m≤111 ∧ q≤158 ∧ (110≤m → r≤50) := by omega

theorem stars (h r t : Nat) (a : 4≤r) (b : 27*h+2*r≤111)
    (c : 2*t+27*h=55*111) (e : t≤3020) : h=3 ∧ t=3012 := by omega

-- audit
#print axioms one
#print axioms two
#print axioms pure
#print axioms budget
#print axioms stars
end Study375
