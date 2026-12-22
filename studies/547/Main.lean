import Std
namespace Study547

theorem roots : 3^5%11=1 ∧ 4^5%11=1 ∧ 5^5%11=1 ∧ 9^5%11=1 ∧
    (7*7-2)%11=3 ∧ (3*3-2)%11=7 := by decide
def subgroup (n : Nat) := [1,3,4,5,9].contains n
theorem ratios : ∀ x : Fin 11, x.val≠0 →
    subgroup x.val ≠ subgroup (11-x.val) := by decide
theorem ways : 2*(2+(10-5))=14 ∧ 9*8*7=504 := by decide

-- audit
#print axioms roots
#print axioms ratios
#print axioms ways
end Study547
