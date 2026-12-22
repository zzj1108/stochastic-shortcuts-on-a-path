import Std
namespace Study535

theorem weight : 2970-53*54=2*54 ∧ 275*2=550 := by decide
theorem decode (x c s : Nat) (a : x≤1) (b : c≤2) (h : s=54*x+c) :
    (2<s ↔ x=1) := by omega
theorem symmetry (x y c d s : Nat)
    (u : c≤2) (v : d≤2) (p : s=54*x+c) (q : s=54*y+d) :
    x=y := by omega

-- audit
#print axioms weight
#print axioms decode
#print axioms symmetry
end Study535
