import GainFormula
import Stability
set_option autoImplicit false
namespace Shortcuts

private theorem relax_swap {V : Type} (d : V → V → Nat) (a b : V) :
    relax d a b = relax d b a := by
  funext x y
  unfold relax; omega

private theorem nearVia {n : Nat} (a b c t x y : Fin n) (ha : pathDist a c≤1)
    (hb : pathDist b t≤1) (B : Nat) (h₀ : B≤pathDist x y)
    (h₁ : B≤pathDist x b+1+pathDist a y) (h₂ : B≤pathDist x c+1+pathDist t y) :
    B ≤ relax pathDist a b x c + 1 + relax pathDist a b t y := by
  have tri := (pathExact n).triangle
  have h₃ := tri x a c
  have h₄ := tri t b y
  have h₅ := tri x c y
  have h₆ := tri c a y
  have h₇ := tri x b y
  have h₈ := tri b t y
  have h₉ : pathDist t b=pathDist b t := by unfold pathDist; omega
  have h₁₀ : pathDist c a=pathDist a c := by unfold pathDist; omega
  unfold relax; omega

-- If corresponding endpoints are at most one station apart, using both chords
-- cannot beat the better of the two one-chord distances.
theorem nearby_pair {n : Nat} (a b c t x y : Fin n) (ha : pathDist a c≤1)
    (hb : pathDist b t≤1) :
    relax (relax pathDist a b) c t x y =
      min (relax pathDist a b x y) (relax pathDist c t x y) := by
  let B := min (relax pathDist a b x y) (relax pathDist c t x y)
  have fwd := nearVia a b c t x y ha hb B (by dsimp [B,relax]; omega)
      (by dsimp [B,relax]; omega) (by dsimp [B,relax]; omega)
  have rev := nearVia b a t c x y hb ha B (by dsimp [B,relax]; omega)
      (by dsimp [B,relax]; omega) (by dsimp [B,relax]; omega)
  rw [relax_swap pathDist b a] at rev
  have mono (i j : Fin n) : relax pathDist a b i j ≤ pathDist i j :=
    Nat.min_le_left _ _
  have h₁ := mono x c
  have h₂ := mono t y
  have h₃ := mono x t
  have h₄ := mono c y
  have h₅ := mono x y
  let old := relax pathDist a b
  let fresh := relax old c t x y
  have upper₀ : fresh ≤ old x y := Nat.min_le_left _ _
  have upper₁ : fresh ≤ old x c+1+old t y :=
    Nat.le_trans (Nat.min_le_right _ _) (Nat.min_le_left _ _)
  have upper₂ : fresh ≤ old x t+1+old c y :=
    Nat.le_trans (Nat.min_le_right _ _) (Nat.min_le_right _ _)
  change fresh = B
  apply Nat.le_antisymm
  · change fresh ≤ min (old x y) (min (pathDist x y) (min _ _))
    change old x c ≤ _ at h₁
    change old t y ≤ _ at h₂
    change old x t ≤ _ at h₃
    change old c y ≤ _ at h₄
    change old x y ≤ _ at h₅
    omega
  · have base : B≤old x y := Nat.min_le_left _ _
    change B ≤ min (old x y) (min _ _)
    change B ≤ old x c+1+old t y at fwd
    change B ≤ old x t+1+old c y at rev
    omega

private theorem oriented {n : Nat} (a b x y : Fin n) (h : a≤b) (hxy : x<y) :
    relax pathDist a b x y =
      min (y.val-x.val) (pathDist x a+1+pathDist b y) := by
  have ha : a.val≤b.val := h
  have hy : x.val<y.val := hxy
  simp only [relax,pathDist]; omega

-- Integer conservation at a single OD pair, represented without signed subtraction.
theorem central_pair_count {n l m : Nat} (hn : n=2*(l+m+1)) (hm : 0<m)
    (x y : Fin n) :
    let a : Fin n := ⟨l,by omega⟩
    let b : Fin n := ⟨l+2*m+1,by omega⟩
    let a' : Fin n := ⟨l+1,by omega⟩
    let b' : Fin n := ⟨l+2*m,by omega⟩
    let dq := relax pathDist a b
    let du := relax pathDist a b'
    let old := relax dq a b' x y
    let newd := relax du a' b x y
    (if x<y then old else 0) + (if x.val≤l ∧ l+2*m+1≤y.val then 1 else 0)
     = (if x<y then newd else 0) + (if l<x.val ∧ x.val≤l+m ∧ l+2*m+1≤y.val then 1 else 0) := by
  dsimp only
  let a : Fin n := ⟨l,by omega⟩
  let b : Fin n := ⟨l+2*m+1,by omega⟩
  let c : Fin n := ⟨l+1,by omega⟩
  let t : Fin n := ⟨l+2*m,by omega⟩
  by_cases hxy : x<y
  · simp only [if_pos hxy]
    have o := nearby_pair a b a t x y (by simp [pathDist]) (by dsimp [b,t,pathDist];omega)
    have nn := nearby_pair a t c b x y (by dsimp [a,c,pathDist]; omega) (by dsimp [t,b,pathDist];omega)
    change relax (relax pathDist a b) a t x y + _ = relax (relax pathDist a t) c b x y + _
    rw [o,nn,oriented a b x y (by change l≤l+2*m+1; omega) hxy,
      oriented a t x y (by change l≤l+2*m; omega) hxy,
      oriented c b x y (by change l+1≤l+2*m+1; omega) hxy]
    have hy : x.val<y.val := hxy
    let C := pathDist x a+1+pathDist b y
    let U := pathDist x a+1+pathDist t y
    let V := pathDist x c+1+pathDist b y
    let D := y.val-x.val
    change min (min D C) (min D U) + _ = min (min D U) (min D V) + _
    have vup (hx : x.val≤l) : V=C+1 := by dsimp [V,C,pathDist,a,c]; omega
    have vdown (hx : l<x.val) : V+1=C := by dsimp [V,C,pathDist,a,c]; omega
    have uup (hh : l+2*m+1≤y.val) : U=C+1 := by dsimp [U,C,pathDist,b,t]; omega
    have udown (hh : y.val<l+2*m+1) : U+1=C := by dsimp [U,C,pathDist,b,t]; omega
    by_cases hh : l+2*m+1≤y.val
    · have hu := uup hh
      by_cases hx : x.val≤l
      · have hv := vup hx
        have cd : C<D := by dsimp [C,D,pathDist,a,b]; omega
        simp only [if_pos (And.intro hx hh)]
        rw [if_neg (show ¬(l<x.val ∧ x.val≤l+m ∧ l+2*m+1≤y.val) by omega)]
        omega
      · have hv := vdown (by omega)
        rw [if_neg (show ¬(x.val≤l ∧ l+2*m+1≤y.val) by omega)]
        by_cases hmidx : x.val≤l+m
        · have cd : C≤D := by dsimp [C,D,pathDist,a,b]; omega
          rw [if_pos (And.intro (by omega) (And.intro hmidx hh))]; omega
        · have cd : D<C := by dsimp [C,D,pathDist,a,b]; omega
          rw [if_neg (show ¬(l<x.val ∧ x.val≤l+m ∧ l+2*m+1≤y.val) by omega)]; omega
    · have hu := udown (by omega)
      rw [if_neg (show ¬(x.val≤l ∧ l+2*m+1≤y.val) by omega),
          if_neg (show ¬(l<x.val ∧ x.val≤l+m ∧ l+2*m+1≤y.val) by omega)]
      by_cases hx : x.val≤l
      · have hv := vup hx; omega
      · have hv := vdown (by omega); omega
  · have hy : y.val≤x.val := by omega
    simp only [if_neg hxy,Nat.zero_add]
    split <;> split <;> omega
end Shortcuts
