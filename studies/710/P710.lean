import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S710
theorem floorCost : ∀ i : Fin 28, 0 < i.val →
    813 ≤ 29*(30-i.val)+(1+i.val^2)*i.val := by decide +kernel
theorem exclude (w B : Nat) (pos : 0 < B) (size : w ≤ 29)
    (a : w ≤ 27 → 870 ≤ B)
    (b : w=28 → ∃ d, 0 < d ∧ d ≤ 27 ∧
      29*(30-d)+(1+d^2)*d ≤ 31*(B-840))
    (c : w=29 → 856 ≤ B) : 855 ≤ B := by
  by_cases x : w=28
  · obtain ⟨d,i,j,q⟩ := b x
    have f : 813 ≤ 29*(30-d)+(1+d^2)*d := floorCost ⟨d,by omega⟩ i
    omega
  · omega
theorem lower (B : Nat) (q : B%2=0) (p : 0 < B)
    (h : B ≤ 840 → ∃ w, w ≤ 29 ∧ 855 ≤ B) : 842 ≤ B := by omega
#print axioms floorCost
#print axioms exclude
#print axioms lower
end S710
