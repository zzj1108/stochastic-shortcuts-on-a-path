import Std
namespace Study337
theorem split (a b : Nat) (h : a+b=10) (o : a≤b) :
 a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 := by omega
theorem bounds (b : Nat) (l : 10≤b) (u : b≤46) (e : b%3=1)
 (a : b≠10) (c : 56-b≠10) : 13≤b ∧ b≤43 := by omega
theorem counts : 160+416+15364=15940 ∧ 424193600+10631302=434824902 := by decide
#print axioms split
#print axioms bounds
#print axioms counts
end Study337
