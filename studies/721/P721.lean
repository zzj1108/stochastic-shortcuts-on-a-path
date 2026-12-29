import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S721
theorem rangeCost : ∀ i : Fin 29, 0 < i.val →
    112 ≤ 2*i.val*(58-2*i.val) := by decide +kernel
theorem cross (w k c : Nat) (x : 0 < k) (y : k ≤ w)
    (q : k%2=0) (z : w ≤ 57) (h : k*(58-k) ≤ c+w) :
    112-w ≤ c := by
  have a := rangeCost ⟨k/2,by omega⟩ (by dsimp; omega)
  dsimp only at a
  rw [show 2*(k/2)=k by omega] at a
  omega
#print axioms rangeCost
#print axioms cross
end S721
