import Std
namespace Study437

theorem charge (E A B X Y : Nat)
    (a : 36*E≤A) (b : 72*E≤A+X) (c : 2*X≤3*Y) (d : Y≤B) :
    60*E≤A+B ∧ (A+B=60*E → A=36*E ∧ 2*X=3*Y ∧ Y=B) := by omega
theorem convert (E K E0 S g : Nat) (a : E≤E0+57*K)
    (b : 60*E0≤S) (c : S=30*g) : 2*E ≤ g+114*K := by omega
theorem ring (a b : Nat) (n : a+b=5) (x : 2≤b) :
    2*a≤3*b ∧ (2*a=3*b → b=2) := by omega

-- audit
#print axioms charge
#print axioms convert
#print axioms ring
end Study437
