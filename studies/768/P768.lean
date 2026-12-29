import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S768
def allowed (w : Nat) : Bool :=
  let M := w*(w-1)
  decide (1584*w ≤ 26532+21*M ∧ 792*w ≤ 26532+5*M ∧ 432*w ≤ 28944+M)
theorem scan : ∀ i : Fin 202, allowed i.val=true → i.val ≤ 24 := by decide +kernel
theorem bound (w K R : Nat) (r : R ≤ 2412) (a : 12*w ≤ K)
    (b : K ≤ R) (c : 2*K ≤ R+w*(w-1))
    (e : 792*w ≤ 11*K+5*(w*(w-1))) (f : 432*w ≤ 12*R+w*(w-1)) : w ≤ 24 := by
  apply scan ⟨w,by omega⟩
  unfold allowed
  exact decide_eq_true (by dsimp; omega)
#print axioms scan
#print axioms bound
end S768
