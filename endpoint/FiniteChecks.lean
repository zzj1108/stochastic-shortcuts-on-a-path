import Shortcuts

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Shortcuts

def total {n : Nat} (d : Fin n → Fin n → Nat) : Nat :=
  ((List.finRange n).map fun x =>
    ((List.finRange n).map fun y => if x<y then d x y else 0).sum).sum

structure Profile where
  solo : Nat
  joint : Nat
deriving DecidableEq, Repr

def profile {n : Nat} (e f : Chord n) : Profile :=
  let base := total (@pathDist n)
  let de := relax pathDist e.1 e.2
  let df := relax pathDist f.1 f.2
  ⟨(base-total de)+(base-total df),base-total (relax de f.1 f.2)⟩

def valid {n : Nat} (e f : Chord n) : Bool :=
  e.1.val+1 < e.2.val && f.1.val+1 < f.2.val && e != f

def score (s : Profile) (on off : Nat) := off*s.solo + on*s.joint

-- For p=on/(on+off), the expected saving has numerator on*score.
theorem states (s : Profile) (g₁ g₂ on off : Nat) (h : g₁+g₂=s.solo) :
    on*off*g₁ + on*off*g₂ + on*on*s.joint = on*score s on off := by
  rw [←Nat.mul_add,h]
  simp only [score,Nat.mul_add,Nat.mul_assoc]

def initial7 : Profile := ⟨30,19⟩
def next7 : Profile := ⟨27,20⟩

theorem witnesses7 :
    profile (n:=7) (0,5) (1,5) = initial7 ∧
    profile (n:=7) (0,4) (1,6) = next7 ∧
    valid (n:=7) (0,5) (1,5) = true ∧ valid (n:=7) (0,4) (1,6) = true := by
  decide

-- Both orders are covered. No precomputed distance table is an input.
theorem pareto7 : ∀ a b c d : Fin 7,
    valid (a,b) (c,d) = true →
    let s := profile (a,b) (c,d)
    (s.solo≤30 ∧ s.joint≤19) ∨ (s.solo≤27 ∧ s.joint≤20) := by
  decide

theorem boundScore (s t : Profile) (on off : Nat)
    (hs : s.solo≤t.solo) (ht : s.joint≤t.joint) :
    score s on off ≤ score t on off :=
  Nat.add_le_add (Nat.mul_le_mul_left off hs) (Nat.mul_le_mul_left on ht)

theorem score7_compare (on off : Nat) :
    (score next7 on off ≤ score initial7 on off ↔ on ≤ 3*off) ∧
    (score initial7 on off ≤ score next7 on off ↔ 3*off ≤ on) := by
  simp only [score,initial7,next7]
  omega

-- Positive open/closed weights parametrize the whole rational interval (0,1).
-- The tie on=3*off is p=3/4; on either side the indicated witness wins.
theorem optimum7 (a b c d : Fin 7) (hv : valid (a,b) (c,d) = true) (on off : Nat) :
    let s := profile (a,b) (c,d)
    (on ≤ 3*off → score s on off ≤ score initial7 on off) ∧
    (3*off ≤ on → score s on off ≤ score next7 on off) := by
  dsimp only
  rcases pareto7 a b c d hv with h|h
  · have h₀ := boundScore _ initial7 on off h.1 h.2
    exact ⟨fun _ => h₀, fun p => Nat.le_trans h₀ ((score7_compare on off).2.mpr p)⟩
  · have h₁ := boundScore _ next7 on off h.1 h.2
    exact ⟨fun p => Nat.le_trans h₁ ((score7_compare on off).1.mpr p), fun _ => h₁⟩

#print axioms states
#print axioms pareto7
#print axioms witnesses7
#print axioms score7_compare
#print axioms optimum7
end Shortcuts
