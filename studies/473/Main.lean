import Std
namespace Study473

theorem parity (a b c d e w : Nat)
    (h : (2*a+1)+(2*b+1)+(2*c+1)+(2*d+1)+(2*e+1)=2*w) : False := by omega
theorem pieces (a c q : Nat) (small : a≤c) (sheets : 4*c≤54+a)
    (room : q+3*a≤54) :
    c≤18 ∧ q+12*c≤216 ∧ (c=18 → q=0) := by omega
theorem globalBound (h t p i : Nat) (total : i+10*p=t) (maximal : i+54*h≤54*t) :
    54*h≤53*t+10*p := by omega
theorem sharp : 15*3+4+5=54 ∧ 9*6=54 := by decide

-- audit
#print axioms parity
#print axioms pieces
#print axioms globalBound
#print axioms sharp
end Study473
