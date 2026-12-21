import Std
namespace Study327
theorem plane (u v : Nat) (a : 2*u+4*v=14) (b : 3*u+10*v=21) :
 u=7 ∧ v=0 := by omega
theorem total : 64+64+57=185 ∧ 2520+5760=8280 := by decide
#print axioms plane
#print axioms total
end Study327
