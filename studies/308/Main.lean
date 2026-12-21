import Std
namespace Study308
theorem row {T : Type} (i j k x y : T) (ne : j ≠ k)
 (a : x=i ∨ y=j) (b : x=i ∨ y=k) : x=i := by
 rcases a with h|h
 · exact h
 rcases b with g|g
 · exact g
 exact False.elim (ne (h.symm.trans g))
#print axioms row
end Study308
