import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S665
theorem remove (a b c d : Bool) :
    (((a ^^ b) ^^ (c ^^ d)) ^^ (a ^^ c) ^^ (b ^^ d)) = false := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide
def dot {I : Type} (xs : List I) (f : I → Bool) : Bool :=
  match xs with
  | [] => false
  | i :: t => f i ^^ dot t f
theorem detect {I V : Type} (rows : V → List I) (p : I → V)
    (R : I → I → Bool) (h : ∀ i, rows (p i) = [i])
    (kill : ∀ x y, dot (rows x) (fun i => dot (rows y) (R i)) = false) :
    ∀ i j, R i j = false := by
  intro i j
  have e := kill (p i) (p j)
  simpa [h,dot] using e

theorem edge (s t d left right : Bool)
    (r : (s ^^ t) = false) (split : d = (s ^^ t))
    (geom : d = (left ^^ right ^^ s))
    (a : left = false) (b : right = false) : s = false ∧ d = false := by
  rw [r] at split
  rw [a,b,split] at geom
  exact ⟨by simpa using geom.symm, split⟩

theorem gap (B : Nat) (ev : B%2=0)
    (sparse : 0 < B → B ≤ 462 → ∃ s : Bool, s = true ∧ s = false) :
    B = 0 ∨ 464 ≤ B := by
  by_cases b : 0 < B ∧ B ≤ 462
  · obtain ⟨s,x,y⟩ := sparse b.1 b.2
    simp [x] at y
  · omega
#print axioms remove
#print axioms detect
#print axioms edge
#print axioms gap
end S665
