import Std
set_option maxHeartbeats 3000000
namespace Completion
-- Coverage on the 392 points off the root
theorem pointCoverage (m missed : Nat)
    (h : missed + 8*50 + (49-m)*49 = 2800) (hm : m ≤ 49) :
    1 ≤ m ∧ missed+1 = 49*m ∧ (m=1 → missed=48) := by omega

def total : List Nat → Nat
  | [] => 0
  | a::xs => a + total xs
theorem lower (xs : List Nat) (h : ∀ a ∈ xs, 1 ≤ a) :
    xs.length ≤ total xs := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons a xs ih =>
    have a1 := h a (by simp)
    have b := ih (fun i hi => h i (by simp [hi]))
    rw [total,List.length_cons]
    omega
theorem partition (xs : List Nat) (h : ∀ a ∈ xs, 1 ≤ a)
    (t : total xs = xs.length) : ∀ a ∈ xs, a=1 := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have b := h a (by simp)
    have hs : ∀ x ∈ xs, 1 ≤ x := fun i hi => h i (by simp [hi])
    have l := lower xs hs
    rw [total,List.length_cons] at t
    intro x hx
    rcases List.mem_cons.mp hx with he|he
    · omega
    · exact ih hs (by omega) x he

theorem deficiency (a b : Nat)
    (f : a + 49 + 7*48 + 42*47 = 2401-42)
    (z : b + 48 + 8*48 + 40*47 = 2401-42) :
    a=0 ∧ b=47 := by omega

-- Mixed block of the commutator, with adjacent products expanded
theorem mixed (jk kj bk kb tk kt meet : Int)
    (h : jk - bk - tk = kj - kb - kt)
    (j : jk-kj = -1) (b : bk-kb = -meet) (a : tk = 0) :
    kt + meet = 1 := by omega

theorem sameHole {Z F L : Type} (C : Z → Z → Prop) (hole : Z → L)
    (hits : F → L → Int) (s : F → Z → Int)
    (sep : ∀ a b, (∀ x, hits x a = hits x b) → a=b)
    (eqn : ∀ x z, s x z + hits x (hole z) = 1)
    (cl : ∀ z w, C z w → ∀ x, s x z = s x w) :
    ∀ z w, C z w → hole z=hole w := by
  intro z w h
  apply sep
  intro x
  have := eqn x z
  have := eqn x w
  have := cl z w h x
  omega

theorem cliqueTest {V : Type} (T : V → V → Prop)
    (s : ∀ x y, T x y → T y x) :
    (∀ x y z, T x y → T y z → T x z) ↔
    (∀ x y, T x y → ∀ z, T x z ↔ T y z) := by
  constructor
  · intro h x y e z
    exact ⟨h y x z (s x y e),h x y z e⟩
  · intro h x y z e f
    exact (h x y e z).mpr f
#print axioms pointCoverage
#print axioms partition
#print axioms deficiency
#print axioms mixed
#print axioms sameHole
#print axioms cliqueTest
end Completion
namespace Completion
theorem reciprocity {L Z : Type} (meet : L → L → Nat) (label hole : Z → L)
    (eq8 : ∀ x, meet x x = 8)
    (low : ∀ x y, x ≠ y → meet x y ≤ 1)
    (inj : ∀ x y, label x = label y → x=y)
    (s : Z → Z → Nat) (bound : ∀ x y, s x y ≤ 1)
    (symm : ∀ x y, s x y + meet (label x) (hole y) =
      s y x + meet (label y) (hole x))
    (other : ∀ y, ∃ t, t ≠ y ∧ hole t = hole y) :
    ∀ x y, label x ≠ hole y := by
  have swap : ∀ x y, label x = hole y → label y = hole x := by
    intro x y h
    apply Classical.byContradiction
    intro ne
    have a := low _ _ ne
    have b := symm x y
    rw [← h,eq8] at b
    have := bound y x
    omega
  intro x y h
  obtain ⟨t,ne,ht⟩ := other y
  exact ne (inj _ _ ((swap x t (h.trans ht.symm)).trans (swap x y h).symm))
#print axioms reciprocity
end Completion
