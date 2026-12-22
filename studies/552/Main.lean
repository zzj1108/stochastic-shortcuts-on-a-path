import Std
namespace Study552

theorem signs : (28%2=0) ∧ (3+5)%2=0 ∧ (3+4)%2=1 := by decide
theorem support : 3*2+5*10=56 ∧ 3*2+2*5+4*10=56 ∧ 56-3*2=50 := by decide
theorem oddRoots (a b c : Nat) (p : a+b+c=5) (q : a=1) (h : b=0 ∨ b=2) :
    c=2 ∨ c=4 := by omega

-- audit
#print axioms signs
#print axioms support
#print axioms oddRoots
end Study552
