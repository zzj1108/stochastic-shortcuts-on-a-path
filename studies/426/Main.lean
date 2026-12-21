import Std
namespace Study426

theorem order (m : Nat) (h : 37 ≤ 10*m) : 4 ≤ m := by omega
theorem residue (a b : Nat) (h : 4*a+2*b=54) : b%2=1 := by omega
theorem packing (a b : Nat) (s : 4*a+b=54) (h : b=0 ∨ 4 ≤ b) :
    a ≤ 12 ∧ (a=12 → b=6) := by omega
theorem core : 10+10*4=50 ∧ 1+7*7=50 := by decide

-- audit
#print axioms order
#print axioms residue
#print axioms packing
#print axioms core
end Study426
