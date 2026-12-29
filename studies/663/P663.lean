import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S663
def bitSum {I : Type} (is : List I) (f : I → Bool) : Bool :=
  match is with
  | [] => false
  | i::t => f i ^^ bitSum t f

theorem linear {I : Type} (is : List I) (f g : I → Bool) :
    bitSum is (fun i => f i ^^ g i) = (bitSum is f ^^ bitSum is g) := by
  induction is with
  | nil => rfl
  | cons i t ih =>
    simp only [bitSum,ih]
    cases f i <;> cases g i <;> cases bitSum t f <;> cases bitSum t g <;> decide

theorem bitEq {I : Type} (is : List I) (f g : I → Bool)
    (e : ∀ i, f i = g i) : bitSum is f = bitSum is g := by rw [funext e]

theorem recover {I L : Type} (cols : L → List I)
    (p : I → L) (X : L → I → Bool) (D : I → I → Bool)
    (privateRow : ∀ j, cols (p j) = [j])
    (equation : ∀ y j,
      (X y j ^^ bitSum (cols y) (X (p j))) =
        bitSum (cols y) (fun k => D k j)) :
    (∀ i j, D i j = (X (p i) j ^^ X (p j) i)) ∧
    (∀ y j, X y j = bitSum (cols y) (fun k => X (p k) j)) := by
  have pair : ∀ i j, D i j = (X (p i) j ^^ X (p j) i) := by
    intro i j
    have h := equation (p i) j
    rw [privateRow] at h
    simpa [bitSum] using h.symm
  refine ⟨pair, ?_⟩
  intro y j
  have h := equation y j
  rw [bitEq _ _ _ (fun k => pair k j), linear] at h
  exact (show ∀ a b c : Bool, (a ^^ c) = (b ^^ c) → a = b from by decide) _ _ _ h

theorem expansion (a b c d e : Bool) :
    ((a ^^ b) ^^ (c ^^ d) ^^ e) =
    ((a ^^ c) ^^ (b ^^ d) ^^ e) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide
theorem positions (w used : Nat) (a : used+1 ≤ w)
    (b : w ≤ 57) : 58-w ≤ 57-used := by omega
#print axioms linear
#print axioms bitEq
#print axioms recover
#print axioms expansion
#print axioms positions
end S663
