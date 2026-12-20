import Std
namespace Projection
theorem weights (n z : Nat) (reg : n=57*49) (total : n+z=2850-57) :
    z=0 := by omega
theorem masks : 84+1+2975=3060 ∧ 8+8+1+32+9+1=59 ∧ 36*35*34=7140*6 := by decide
theorem ray (L d : Nat) (cap : L≤249) (h : 8*33≤L+7*d) :
 d≥3 ∧ (8*34≤L+7*d → d≥4) := by omega
theorem rebuild (p n : Nat) (hp : p≥93) (hn : n+24=p) : n>49 := by omega
theorem bound (p l : Nat) (loss : p+l=400) (h : 57*35≤8*l) : p≤150 := by omega
#print axioms weights
#print axioms masks
#print axioms ray
#print axioms rebuild
#print axioms bound
end Projection
