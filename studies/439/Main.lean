import Std
namespace Study439

set_option maxHeartbeats 2000000 in
theorem numeric : ∀ k : Fin 117, let K:=k.val
    (K≤35 → K*K≤K+1190) ∧ (36≤K → K≤37 → K*K+2844≤115*K) ∧
    (39≤K → K≤57 → 7*(K*K)+16029≤684*K) ∧
    (58≤K → 7*(K*K)+48662≤1245*K) := by decide

theorem bound (K n a z L : Nat) (lo : 1≤K) (hi : K≤116)
    (base : 1230+8*min K 32 ≤ n) (pairs : 20*L+K ≤ K*K)
    (f : 115*K+2*a+2*z+12*L ≤ 2*n+K*K) (iso : K≤2*a+z)
    (s : 1629*K+42*L ≤ 42*n+12*a+7*(K*K)) :
    8000+64*K+2*L ≤ 7*n+2*a := by
  have h := numeric ⟨K,by omega⟩
  change (K≤35 → K*K≤K+1190) ∧ (36≤K → K≤37 → K*K+2844≤115*K) ∧
    (39≤K → K≤57 → 7*(K*K)+16029≤684*K) ∧ (58≤K → 7*(K*K)+48662≤1245*K) at h
  by_cases p : K≤35
  · have := h.1 p
    omega
  by_cases q : K≤37
  · have := h.2.1 (by omega) q
    omega
  by_cases r : K=38
  · subst K
    omega
  by_cases t : K≤57
  · have := h.2.2.1 (by omega) t
    omega
  · have := h.2.2.2 (by omega)
    omega
theorem boundary (n a z L : Nat) (h : 1486≤n) (f : 1463+a+z+6*L≤n)
    (i : 38≤2*a+z) (e : 7*n+2*a=8000+64*38+2*L) :
    n=1486 ∧ a=15 ∧ z=8 ∧ L=0 := by omega

-- audit
#print axioms numeric
#print axioms bound
#print axioms boundary
end Study439
