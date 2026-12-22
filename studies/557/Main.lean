import Std
namespace Study557

theorem four (x y t : Nat) (p : x=0 ∨ 4≤x) (q : y=0 ∨ 4≤y)
    (h : 6≤x+y) (s : x-4+(y-4)≤t) :
    34≤5*(x+y)+2*t ∧ (5*(x+y)+2*t=34 ↔ x+y=6 ∧ t=2) := by omega
theorem sharp : (6:Nat)-4+(0-4)=2 ∧ 5*(6+0)+2*2=34 ∧
    (4:Nat)-4+(4-4)=0 := by decide
theorem price (B Y a : Nat) (p : 34*(1375*a)≤5*B+2*Y)
    (q : 8250*a≤B) : 71500*a≤8*B+2*Y := by omega

-- audit
#print axioms four
#print axioms sharp
#print axioms price
end Study557
