import Std
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace Exterior200
theorem pairCounts (a b c : Nat) (x : 1+a+(1+b)=4)
    (y : 1+b+(1+c)=4) (z : 1+c+(1+a)=4) :
    a=1 ∧ b=1 ∧ c=1 := by omega
theorem forced (d s : Nat) (u : d≤3) (h : 3 ∣ 4*d+3*s)
    (g : 5≤4*d+3*s) (r : d=0 → s≤1) : d=3 := by omega
theorem word (a b c d e f : Nat) (n : a+b+c+d+e+f=3)
    (h : a+b≤1 ∧ b+c≤1 ∧ c+d≤1 ∧ d+e≤1 ∧ e+f≤1 ∧ f+a≤1) :
    (a=1 ∧ b=0 ∧ c=1 ∧ d=0 ∧ e=1 ∧ f=0) ∨
    (a=0 ∧ b=1 ∧ c=0 ∧ d=1 ∧ e=0 ∧ f=1) := by omega
#print axioms pairCounts
#print axioms forced
#print axioms word
end Exterior200
