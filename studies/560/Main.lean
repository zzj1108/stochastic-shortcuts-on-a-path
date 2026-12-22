import Std
namespace Study560

theorem weight (x y t f : Nat) (p : 4*f≤x+y)
    (q : f=1 → 6≤x+y ∧ 34≤5*(x+y)+2*t) :
    32*f+(if f=1 then 20 else 0)≤8*(x+y)+2*t := by
  split <;> omega
theorem localCount (a n : Nat) (h : a=4 ∨ a=5)
    (p : 2*n=110+55*(4*a+54*(5-a))) :
    (a=4 ∧ n=1980) ∨ (a=5 ∧ n=605) := by omega
theorem interval (a n P g b y : Nat) (h : a=4 ∨ a=5)
    (p : 2*n=110+55*(4*a+54*(5-a))) (q : n≤P)
    (r : P+g=266266000) (s : 32*(2750*a)+20*2750*(5-a)≤8*b+2*y)
    (z : 2*(2750*a)+8*b+2*y≤24*g+44550) :
    (a=4 ∧ 1980≤P ∧ P≤266249981 ∧ 16019≤g) ∨
    (a=5 ∧ 605≤P ∧ P≤266248377 ∧ 17623≤g) := by omega

-- audit
#print axioms weight
#print axioms localCount
#print axioms interval
end Study560
