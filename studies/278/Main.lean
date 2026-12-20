import Std
set_option autoImplicit false
namespace Ten
def penalty (n : Nat) := (n-1)*(n-2)/2
theorem step : ∀ r : Fin 8, penalty (r.val+1)=penalty r.val+(r.val-1) := by
  unfold penalty
  decide +kernel
theorem four : ∀ r : Fin 9, penalty r.val≤5 → r.val≤4 := by
  unfold penalty
  decide +kernel
theorem frame (a b c : Nat) (p : a≤4) (q : b≤4) (r : c≤4)
    (cover : 10+3≤a+b+c) : False := by omega
theorem ten (D excess : Nat) (base : D=35+excess) (checked : ¬excess≤5) :
    D≥41 := by omega
theorem preliminary (L : Nat) (hi : L≤233) :
    L<238 ∧ L+49<24+7*38 ∧ L+56<26+7*39 := by omega
theorem capacity : ∀ p q : Fin 150,
    ((p.val,q.val) ∈ ([(130,131),(126,131),(131,136),(134,137),(135,138),
      (129,139),(126,139),(139,140),(134,140)] : List (Nat × Nat))) →
      p.val < q.val := by
  intro p q h
  simp at h
  rcases h with h|h|h|h|h|h|h|h|h <;> omega

theorem gap (P L : Nat) (n : P+L=400) (old : P=400 ∨ P≤169)
    (step : 231≤L → L≤233 → 57*33≤8*L) : P=400 ∨ P≤166 := by
  by_cases h : 231≤L ∧ L≤233
  · have := step h.1 h.2;omega
  omega
#print axioms step
#print axioms four
#print axioms frame
#print axioms ten
#print axioms preliminary
#print axioms capacity
#print axioms gap
end Ten
