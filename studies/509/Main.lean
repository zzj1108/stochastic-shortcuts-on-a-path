import Std
namespace Study509

theorem twoForks (n : Nat) : 2*(4*(n+1)+4)=2*(4*n+8) := by omega
theorem arms (a b c : Nat) (h : a=1) (l : b=2) (m : c≤4) : 1+a+b+c≤8 := by omega
theorem boundary : 10+5+5=20 ∧ 15+10+5=30 ∧ 2*(4+4)=2*(4*2) := by decide

-- audit
#print axioms twoForks
#print axioms arms
#print axioms boundary
end Study509
