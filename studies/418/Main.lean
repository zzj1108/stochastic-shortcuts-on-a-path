import Std
namespace Study418

theorem counts (a b : Nat) (h : a+b=7) (s : 3*a+4*b=24) :
    a=4 ∧ b=3 := by omega

theorem omitted (k w : Nat) (h : 3*k=6*3) (b : k+w=7) : w=1 := by omega

theorem collision (f : Fin 4 → Fin 3) (h : ∀ i, f i ≠ 0) :
    f 0 = f 1 ∨ f 0 = f 2 ∨ f 1 = f 2 := by
  have a := h 0
  have b := h 1
  have c := h 2
  omega

theorem edge (D m : Nat) (e : D = 6*m) (lo : 72 ≤ D) (no : D ≠ 72) :
    78 ≤ D := by omega

theorem incident (S triples : Nat) (e : S = 18 * triples) (lo : 8*78 ≤ S) :
    630 ≤ S := by omega

-- audit
#print axioms counts
#print axioms omitted
#print axioms collision
#print axioms edge
#print axioms incident
end Study418
