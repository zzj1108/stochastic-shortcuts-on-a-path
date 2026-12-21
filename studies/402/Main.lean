import Std
namespace Study402

def val (x : Bool) := if x then 1 else 0
theorem rectangle (a b : Bool) :
    (val a+val b)^2=val a+val b+2*val (a && b) ∧
    val (a ^^ b)+2*val (a && b)=val a+val b := by
  cases a <;> cases b <;> decide
theorem margins (d p r c : Nat) (h : d+2*p=1540*56)
    (u : r+2*p=86240) (v : c+2*p=86240) : r=c ∧ r=d ∧ p≤43120 := by omega
theorem global (d p s : Nat) (a : d+2*s=92625*86240)
    (b : s=15*p) : p≤266266000 ∧ d=30*(266266000-p) := by omega
theorem even : 28%2=0 := by decide

-- audit
#print axioms rectangle
#print axioms margins
#print axioms global
#print axioms even
end Study402
