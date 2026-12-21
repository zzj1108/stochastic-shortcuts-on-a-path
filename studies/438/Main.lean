import Std
namespace Study438

theorem point : ∀ x : Fin 58, let t:=x.val
    3*t ≤ t*t+2 ∧ 5*t ≤ t*t+6 ∧ 26+22*t ≤ 7*(t*t)+42 ∧
    (5≤t → 3*t+12 ≤ t*t+2 ∧ 5*t+6 ≤ t*t+6) := by decide
theorem first (n K a z L sq : Nat) (s : sq+2*a=K*K+56*K)
    (b : 3*(57*K)+2*z+12*L≤sq+2*n) :
    115*K+2*a+2*z+12*L ≤ 2*n+K*K := by omega
theorem second (n K a L sq : Nat) (s : sq+2*a=K*K+56*K)
    (b : 5*(57*K)+2*K+6*L ≤ sq+6*n+2*a)
    (c : 35*(57*K)+26*K+42*L ≤ 7*sq+42*n+26*a) :
    231*K+6*L≤6*n+K*K ∧ 1629*K+42*L ≤ 42*n+12*a+7*(K*K) := by omega
theorem subset (n : Nat) (h : 231*114 ≤ 6*n+114*114) : 2223 ≤ n := by omega

-- audit
#print axioms point
#print axioms first
#print axioms second
#print axioms subset
end Study438
