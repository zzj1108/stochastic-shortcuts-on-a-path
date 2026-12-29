import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S770
structure Record (B : Nat) where
  w : Nat
  K : Nat
  rigidity : 30 ≤ w
  small : 12*w ≤ K
  degree : K ≤ 2*B
  pairs : 2*K ≤ 2*B+w*(w-1)
  primary : 792*w ≤ 11*K+5*(w*(w-1))
  mixed : 432*w ≤ 24*B+w*(w-1)
theorem grid : ∀ i : Fin 202, 30 ≤ i.val →
    let w := i.val
    let M := w*(w-1)
    26532+21*M < 1584*w ∨ 26532+5*M < 792*w ∨ 28944+M < 432*w := by decide +kernel
theorem floor (B : Nat) (p : 0 < B) (e : B%2=0)
    (data : 0 < B → B ≤ 1206 → Record B) : 1208 ≤ B := by
  by_cases q : B ≤ 1206
  · obtain ⟨w,K,r,s,d,t,a,b⟩ := data p q
    have h := grid ⟨w,by omega⟩ r
    dsimp only at h
    omega
  · omega
#print axioms grid
#print axioms floor
end S770
