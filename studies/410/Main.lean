import Std
namespace Study410

theorem unit (sumD total g : Nat) (h : 5*total=2*sumD) (a : sumD=30*g) :
    total=12*g := by omega
theorem constantZero (g P : Nat) (s : g+P=266266000)
    (e : 2*58094400≤12*g) : 9682400≤g ∧ P≤256583600 := by omega
theorem mixed (n u g : Nat) (c : 3250*1628≤5*n)
    (cost : 2*n+3*u≤12*g) : 1058200≤n ∧ 176367≤g := by omega
theorem force (P g n u : Nat) (hi : 266089634≤P) (sum : g+P=266266000)
    (budget : 2*n+3*u≤12*g) (lower : n>0 → 3250*1628≤5*n) :
    n=0 ∧ u≤4*g := by
  by_cases h : n>0
  · have := mixed n u g (lower h) budget
    omega
  · omega

-- audit
#print axioms unit
#print axioms constantZero
#print axioms mixed
#print axioms force
end Study410
