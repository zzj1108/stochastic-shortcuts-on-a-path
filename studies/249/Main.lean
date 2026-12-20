import Std
set_option autoImplicit false
namespace Fan

variable {Point Line : Type}

-- Arbitrary point tests, e.g. a particular edge whose two ends a line meets.
def load (s : List Line) (b : Line → Point → Bool) (test : Line → Bool)
    (x : Point) : Nat :=
  (s.filter (fun l => test l && b l x)).length

theorem empty_at (s : List Line) (b : Line → Point → Bool) (test : Line → Bool)
    (x : Point) (off : ∀ l ∈ s, b l x = false) : load s b test x = 0 := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    have aa := off a (by simp)
    have recu := ih (fun l h => off l (by simp [h]))
    simpa [load,List.filter,aa] using recu

-- Away from the common point, pairwise disjointness makes the individual
-- capacity tests sufficient. At the anchor their sum must be checked.
theorem criterion (s : List Line) (b : Line → Point → Bool) (test : Line → Bool)
    (w : Point) (R : Point → Nat)
    (dis : s.Pairwise (fun a c => ∀ x, x ≠ w → b a x = true → b c x = false))
    (single : ∀ a ∈ s, ∀ x, test a = true → b a x = true → 1 ≤ R x)
    (root : load s b test w ≤ R w) : ∀ x, load s b test x ≤ R x := by
  intro x
  by_cases h : x=w
  · exact h.symm ▸ root
  clear root
  induction s with
  | nil => simp [load]
  | cons a s ih =>
    rw [List.pairwise_cons] at dis
    have recu := ih dis.2 (fun l m => single l (by simp [m]))
    by_cases e : (test a && b a x) = true
    · have u := Bool.and_eq_true _ _ |>.mp e
      have z := empty_at s b test x (fun l hl => dis.1 l hl x h u.2)
      have k := single a (by simp) x u.1 u.2
      unfold load at z ⊢
      simp [List.filter,e,z,k]
    · simpa [load,List.filter,e] using recu

def total (s : List Line) (f : Line → Nat) := (s.map f).sum

theorem size (s : List Line) (f : Line → Nat)
    (useful : ∀ a ∈ s, 1 ≤ f a) : s.length ≤ total s f := by
  induction s with
  | nil => simp [total]
  | cons a s ih =>
    have z := ih (fun l h => useful l (by simp [h]))
    have t := useful a (by simp)
    simp only [total,List.map_cons,List.sum_cons,List.length_cons] at z ⊢
    omega

theorem transpose (s : List Line) (e : List Point) (f : Line → Point → Nat) :
    total s (fun l => total e (f l)) = total e (fun q => total s (fun l => f l q)) := by
  have sumadd (a c : Point → Nat) :
      total e (fun t => a t + c t) = total e a + total e c := by
    induction e with
    | nil => rfl
    | cons x xs ih => simp only [total,List.map_cons,List.sum_cons] at *; omega
  induction s with
  | nil =>
    clear sumadd
    induction e with
    | nil => rfl
    | cons x xs ih => simpa [total] using ih
  | cons a s ih =>
    change total e (f a) + total s (fun l => total e (f l)) =
      total e (fun q => f a q + total s (fun l => f l q))
    rw [sumadd,ih]

theorem fourteen (s : List Line) (e : List Point) (f : Line → Point → Nat)
    (useful : ∀ a ∈ s, 1 ≤ total e (f a))
    (budget : total e (fun q => total s (fun l => f l q)) ≤ 14) : s.length ≤ 14 := by
  rw [← transpose] at budget
  exact Nat.le_trans (size s _ useful) budget
#print axioms criterion
#print axioms transpose
#print axioms fourteen
end Fan
