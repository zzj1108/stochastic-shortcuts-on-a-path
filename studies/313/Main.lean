import Std
namespace Study313
theorem pairing (even extra : Nat) (a : 2*even+extra=56)
 (b : 55-even≤27) : even=28 ∧ extra=0 := by omega
theorem intertwine {T U : Type} (f : T → U) (g : U → U) (x y : T)
 (h : g (f x)=f y) (j : ∀ z, g (g z)=z) : g (f y)=f x := by
 rw [← h,j]
#print axioms pairing
#print axioms intertwine
end Study313
