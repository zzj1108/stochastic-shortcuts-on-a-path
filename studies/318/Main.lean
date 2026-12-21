import Std
namespace Study318
theorem degrees : ((List.range 28).filter fun k => k>0 && k%5==0)=[5,10,15,20,25] := by decide
theorem roots (a b : Nat) (h : a+b=55) (j : 10+2*a=4*b) :
 a=35 ∧ b=20 := by omega
#print axioms degrees
#print axioms roots
end Study318
