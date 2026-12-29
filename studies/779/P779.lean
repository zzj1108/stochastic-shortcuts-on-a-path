import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S779
theorem grid : ∀ i : Fin 1566, let s := i.val+60
    3*3320+s*(s-58) ≤ 168*s ∨ 3250*3320 ≤ 50*s*(3250-s) := by decide +kernel
theorem large (s cut : Nat) (a : 60 ≤ s) (b : s ≤ 1625)
    (p : 168*s ≤ 3*cut+s*(s-58)) (q : 50*s*(3250-s) ≤ 3250*cut) :
    3320 ≤ cut := by
  have h := grid ⟨s-60,by omega⟩
  dsimp only at h
  rw [show s-60+60=s by omega] at h
  omega
theorem join (s B m c : Nat) (lo : 58 ≤ s) (p : s%2=0)
    (u : 3248 ≤ c) (a : c ≤ 2*B) (b : c ≤ 2*m)
    (x : s=58 → 1666 ≤ B) (y : 60 ≤ s → 3320 ≤ c) :
    1660 ≤ B ∧ 1624 ≤ m := by omega
#print axioms grid
#print axioms large
#print axioms join
end S779
