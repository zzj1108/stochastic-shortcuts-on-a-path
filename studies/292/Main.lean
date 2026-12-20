import Std
namespace Separation
theorem common (t u d : Nat) (h : 57≤u+d) : 57-u-t≤d-t := by omega
theorem payment (a b h : Int) (x : a≤h) (y : b≤h) : a+b≤2*h := by omega
theorem first (m : Nat) (h : 4168601317223925≤3449903189488*m) :
    1209≤m ∧ ¬m≤604+604 := by omega
theorem second (m : Nat) (h : 186344566539043941≤131544889486085*m) :
    1417≤m ∧ ¬m≤708+708 := by omega
theorem decode {X Y : Type} (a b obs : X → Y) (i : X)
    (h : a i≠b i) : a i≠obs i ∨ b i≠obs i := by
  by_cases k : a i=obs i
  · exact Or.inr (fun u => h (k.trans u.symm))
  exact Or.inl k
#print axioms common
#print axioms payment
#print axioms first
#print axioms second
#print axioms decode
end Separation
