import Std
namespace Study491

theorem transform (d s : Int) (a : d+s=53) : 40*d+121=2241-40*s ∧ 213-4*d=1+4*s := by omega
theorem constants : 947*3080=6641*439+1361 ∧ 947+121*213=160*163+640 ∧
    947+40*213=8983+4*121 := by decide
theorem ranges (c q : Int) (l : -640≤q) (u : q≤640) :
    (q=8983-160*c → 53≤c ∧ c≤60) ∧ (q=947-160*c → 2≤c ∧ c≤9) := by omega
theorem returnBound (t : Int) (h : t= -2 ∨ t=0 ∨ t= -1 ∨ t=7 ∨ t= -8) :
    t*t+t≤56 := by
  rcases h with a|a|a|a|a <;> subst t <;> decide

-- audit
#print axioms transform
#print axioms constants
#print axioms ranges
#print axioms returnBound
end Study491
