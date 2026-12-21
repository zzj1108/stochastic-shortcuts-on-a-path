import Std
namespace Study423

theorem step (d : Nat) (a : d < 11) (b : (5*d)%11=0) : d=0 := by omega
theorem chain (a b c d e : Nat) (p : a=b) (q : b=c) (r : c=d) (s : d=e) :
    a=e := by omega
theorem budget (constant changed total peak : Nat) (a : constant+changed=3025)
    (b : constant ≤ 11*5*5) (c : 2*changed ≤ total) (d : total ≤ 5*peak) :
    5500 ≤ total ∧ 1100 ≤ peak := by omega
theorem midpoint (a b : Nat) (e : a=b) (u : a<55) (h : (a+b)%55=1) :
    a=28 ∧ b=28 := by omega

-- audit
#print axioms step
#print axioms chain
#print axioms budget
#print axioms midpoint
end Study423
