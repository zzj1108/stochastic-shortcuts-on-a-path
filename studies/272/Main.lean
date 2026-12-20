import Std
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace Quota

theorem assist (t c : Nat) (small : t≤5) (aux : c≤t-1)
    (support : c=t-1 → c=7) : c≤t-2 := by omega

theorem stronger : ∀ a : Fin 6, ∀ p : Fin 22, 1 ≤ a.val →
    ((64*(7*(7-a.val)) ≤ (56-p.val)*(7+7*(7-a.val))) ∨
     (64*(1+7*(7-a.val)) ≤ (57-p.val)*(8+7*(7-a.val)))) →
    p.val+2*(6-a.val) ≤ 16 := by decide +kernel

theorem discount (count usage planes bound : Nat) (cap : usage≤49)
    (localSum : planes + 12*count ≤ bound + 2*usage) :
    planes+2*(6*count-49) ≤ bound ∨ 6*count<49 := by omega

theorem pairFallback (L s : Nat) (limit : L≤221) (budget : 24+s≤L+49)
    (allExpensive : 7*38≤s) : False := by omega

theorem mixFallback (L s : Nat) (limit : L≤221) (budget : 26+s≤L+56)
    (allImpure : 7*36≤s) : False := by omega

#print axioms assist
#print axioms stronger
#print axioms discount
#print axioms pairFallback
#print axioms mixFallback
end Quota
