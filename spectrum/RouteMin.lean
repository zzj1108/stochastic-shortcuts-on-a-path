import Reflection
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace PathLaw
open Shortcuts
variable {n : Nat}

def d1 (a b : Fin n) := relax pathDist a b
def bypass (a c : Fin n) (k : Nat) (x y : Fin n) :=
  min (pathDist x y) (min (pathDist x a+2+k+pathDist c y) (pathDist x c+2+k+pathDist a y))

def candidate (a b c d x y : Fin n) :=
  min (min (d1 a b x y) (d1 c d x y))
    (min (bypass a c (pathDist b d) x y) (bypass b d (pathDist a c) x y))

private theorem symmD (a b : Fin n) : pathDist a b = pathDist b a := by unfold pathDist;omega

private theorem along (a b c d x y : Fin n)
    (wide : pathDist a c≤pathDist b c) (wide' : pathDist b d≤pathDist a d)
    (B : Nat) (_dir : B≤pathDist x y)
    (_ea : B≤pathDist x a+1+pathDist b y) (eb : B≤pathDist x b+1+pathDist a y)
    (ff : B≤pathDist x c+1+pathDist d y)
    (_bl : B≤pathDist x a+2+pathDist b d+pathDist c y)
    (br : B≤pathDist x b+2+pathDist a c+pathDist d y)
    (bl' : B≤pathDist x c+2+pathDist b d+pathDist a y) :
    B ≤ d1 a b x c + 1 + d1 a b d y := by
  have tri := (pathExact n).triangle
  have z₁ := tri x a c
  have z₂ := tri d b y
  have z₃ := tri b d y
  have z₄ := tri x c a
  have z₅ := tri x b y
  have z₆ := tri x a y
  have z₇ := tri a c y
  rw [symmD d b] at z₂
  rw [symmD c a] at z₄
  unfold d1 relax
  rw [symmD d b,symmD d a]
  omega

/-- The two local bypasses include routes that use both chords in opposite
directions. Omitting them changes one branch of the limiting envelope. -/
theorem four_routes (a b c d x y : Fin n)
    (ac : pathDist a c ≤ pathDist b c) (bd : pathDist b d ≤ pathDist a d) :
    bothDist (a,b) (c,d) x y = candidate a b c d x y := by
  let B := candidate a b c d x y
  have h : B≤d1 a b x y := by dsimp [B,candidate];omega
  have h' : B≤d1 c d x y := by dsimp [B,candidate];omega
  have l : B≤bypass a c (pathDist b d) x y := by dsimp [B,candidate];omega
  have r : B≤bypass b d (pathDist a c) x y := by dsimp [B,candidate];omega
  have dem : B≤d1 a b x c+1+d1 a b d y := by
    apply along a b c d x y ac bd
    all_goals first | (unfold d1 relax at h h'; omega) | (unfold bypass at l r;omega)
  have dem' : B≤d1 a b x d+1+d1 a b c y := by
    have swap (u v : Fin n) : d1 a b u v=d1 b a u v := by unfold d1 relax;omega
    rw [swap x d,swap c y]
    apply along b a d c x y bd ac
    all_goals first | (unfold d1 relax at h h'; omega) | (unfold bypass at l r;omega)
  change min (d1 a b x y) (min (d1 a b x c+1+d1 a b d y) (d1 a b x d+1+d1 a b c y))=B
  apply Nat.le_antisymm
  · let v := bothDist (a,b) (c,d) x y
    have v₁ : v≤d1 a b x y := Nat.min_le_left _ _
    have v₂ : v≤d1 a b x c+1+d1 a b d y :=
      Nat.le_trans (Nat.min_le_right _ _) (Nat.min_le_left _ _)
    have v₃ : v≤d1 a b x d+1+d1 a b c y :=
      Nat.le_trans (Nat.min_le_right _ _) (Nat.min_le_right _ _)
    change v≤B
    dsimp only [B,candidate]
    refine Nat.le_min.mpr ⟨Nat.le_min.mpr ⟨v₁,?_⟩,Nat.le_min.mpr ⟨?_,?_⟩⟩
    · have hxc : d1 a b x c≤pathDist x c := Nat.min_le_left _ _
      have hxd : d1 a b x d≤pathDist x d := Nat.min_le_left _ _
      have hcy : d1 a b c y≤pathDist c y := Nat.min_le_left _ _
      have hdy : d1 a b d y≤pathDist d y := Nat.min_le_left _ _
      have hxy : d1 a b x y≤pathDist x y := Nat.min_le_left _ _
      change v ≤ min (pathDist x y) (min (pathDist x c+1+pathDist d y) (pathDist x d+1+pathDist c y))
      omega
    · have hxy : d1 a b x y≤pathDist x y := Nat.min_le_left _ _
      have hxc : d1 a b x c≤pathDist x c := Nat.min_le_left _ _
      have hcy : d1 a b c y≤pathDist c y := Nat.min_le_left _ _
      have hxd : d1 a b x d≤pathDist x a+1+pathDist b d :=
        Nat.le_trans (Nat.min_le_right _ _) (Nat.min_le_left _ _)
      have hdy : d1 a b d y≤pathDist d b+1+pathDist a y :=
        Nat.le_trans (Nat.min_le_right _ _) (Nat.min_le_right _ _)
      rw [symmD d b] at hdy
      unfold bypass;omega
    · have hxy : d1 a b x y≤pathDist x y := Nat.min_le_left _ _
      have hxd : d1 a b x d≤pathDist x d := Nat.min_le_left _ _
      have hdy : d1 a b d y≤pathDist d y := Nat.min_le_left _ _
      have hxc : d1 a b x c≤pathDist x b+1+pathDist a c :=
        Nat.le_trans (Nat.min_le_right _ _) (Nat.min_le_right _ _)
      have hcy : d1 a b c y≤pathDist c a+1+pathDist b y :=
        Nat.le_trans (Nat.min_le_right _ _) (Nat.min_le_left _ _)
      rw [symmD c a] at hcy
      unfold bypass;omega
  · exact Nat.le_min.mpr ⟨h,Nat.le_min.mpr ⟨dem,dem'⟩⟩
#print axioms four_routes
end PathLaw
