import Std
namespace Study554

theorem residue (t m : Int) (a : (t*(1-m))%11=1) (e : 2*t=12 ∨ 2*t=56) :
    m%11=10 := by
  rcases e with e|e
  · have u : t=6 := by omega
    subst t
    omega
  · have u : t=28 := by omega
    subst t
    omega
theorem rest (n : Nat) (h : n=11 ∨ n=55) : (55/n-1)%2=0 := by
  rcases h with h|h <;> subst n <;> decide
theorem pair (a b : Nat) (p : a≠b) (q : a+b=56) : a≠28 := by omega

-- audit
#print axioms residue
#print axioms rest
#print axioms pair
end Study554
