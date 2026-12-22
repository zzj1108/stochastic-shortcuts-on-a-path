import Std
namespace Study539

theorem translate (v b : Int) (e : b=224-v) :
    (v≤33 ∨ v=224) ↔ (191≤b ∨ b=0) := by omega
theorem narrow (b v : Int) (e : b=224-v) (p : b=0 ∨ 200≤b) :
    v=224 ∨ v≤24 := by omega
theorem lines (r m : Nat) (a : 45*r≤265) (b : 265≤55*r)
    (c : 54*m=2970*r) : r=5 ∧ m=275 := by omega
theorem orthogonal : 5*54=270 ∧ 2970-271=2699 ∧ 56-6=50 := by decide

-- audit
#print axioms translate
#print axioms narrow
#print axioms lines
#print axioms orthogonal
end Study539
