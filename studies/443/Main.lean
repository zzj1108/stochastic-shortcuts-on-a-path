import Std
namespace Study443

theorem orderPair (i j k l : Nat) (a : i<j) (b : k<l)
    (h : (i=k ∧ j=l) ∨ (i=l ∧ j=k)) : i=k ∧ j=l := by omega
theorem counts (N m : Nat) (a : 2*N=3250*3192) (b : 2*m=56*55) :
    N=5187000 ∧ m=1540 ∧ N*m=7987980000 := by
  have u : N=5187000 := by omega
  have v : m=1540 := by omega
  subst N m
  decide
theorem globalBound (P B U : Nat) (a : 30*P+3*B=7987980000) (b : B≤U) :
    10*P+B=2662660000 ∧ B%10=0 ∧ 266266000≤P+U/10 := by omega

-- audit
#print axioms orderPair
#print axioms counts
#print axioms globalBound
end Study443
