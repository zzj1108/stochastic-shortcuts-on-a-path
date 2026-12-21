import Std
namespace Study314
theorem rankIneq (a b r : Int) (h : r≤a) (j : r≤b) :
 a-b≤a+b-2*r ∧ b-a≤a+b-2*r := by omega
theorem star (tr : Int) (h : 15*tr=8*56+112-50) (j : tr≤2) : False := by omega
theorem exclude : ((List.range 57).filter fun b => 56%b==0 && b%5==1)=[1,56] := by decide
#print axioms rankIneq
#print axioms star
#print axioms exclude
end Study314
