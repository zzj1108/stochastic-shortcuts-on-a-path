import Std
namespace Study502

theorem endpoints : 2370*3080=16621*439+2981 ∧ 2370+68373=400*163+5543 ∧
    100*213=20016+4*321 := by decide
theorem range (q c : Int) (l : -5543≤q) (u : q≤5543) :
    (q=22386-400*c → 43≤c ∧ c≤69) ∧ (q=2370-400*c → c≤19) := by omega
theorem localMean (s : Nat) (a : 40000*s≤100*163*22386+321*5543) :
    s≤9166 ∧ s<163*57 := by omega

-- audit
#print axioms endpoints
#print axioms range
#print axioms localMean
end Study502
