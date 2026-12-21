import Std
namespace Study332
theorem orbits : 3*4032+3*20160=72576 ∧ 3*22+3*4=78 := by decide
theorem exhausted (n : Nat) (h : n+24+24+24+4+2=78) : n=0 := by omega
#print axioms orbits
#print axioms exhausted
end Study332
