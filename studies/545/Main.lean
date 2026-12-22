import Std
namespace Study545

theorem dimensions (r : Nat) (p : r+1≥4) (q : r≤2) : False := by omega
def distinctImages (p a b : Nat) :=
  ((List.range p).map (fun x => (a*x*x+b*x)%p)).eraseDups.length=p
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem reflected : ∀ a b : Fin 11, 0<a.val →
    ¬distinctImages 11 a.val b.val := by
  unfold distinctImages
  decide
theorem reflectedFive : ∀ a b : Fin 5, 0<a.val →
    ¬distinctImages 5 a.val b.val := by
  unfold distinctImages
  decide

-- audit
#print axioms dimensions
#print axioms reflected
#print axioms reflectedFive
end Study545
