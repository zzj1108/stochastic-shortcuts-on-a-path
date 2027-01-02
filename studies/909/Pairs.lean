import Frame
set_option maxHeartbeats 4000000
namespace Capacity909
open Star908 T907
variable {G : Graph}

-- Keep the 54 diagonal returns throughout the double count.
theorem boost {α : Type} (xs : List α) (z : α) (f g : α → Nat) (k : Nat)
    (hz : z∈xs) (le : ∀ x∈xs, f x≤g x) (own : f z+k≤g z) :
    total xs f+k≤total xs g := by
  induction xs with
  | nil => simp at hz
  | cons a l ih =>
    have r : ∀ x∈l, f x≤g x := fun x h => le x (by simp [h])
    change f a + total l f + k ≤ g a + total l g
    rcases List.mem_cons.mp hz with h|h
    · have := sumLe l f g r
      rw [h] at own
      omega
    · have := ih h r
      have := le a (by simp)
      omega

noncomputable def cost (d : Frame G) (z x : Arc) :=
  edge G z x + walks (edge G) d.A z x + walks (edge G) d.I z x

theorem covered (d : Frame G) (z : Arc) (hz : z∈d.S) (x : Arc) (hx : x∈d.S) :
    diff z x ≤ cost d z x := by
  unfold cost diff
  split
  · omega
  next h =>
    rcases d.reach z hz x hx h with near | ⟨u,hu,a,c⟩
    · have f : edge G z x=1 := if_pos near
      omega
    · have f : edge G z u=1 := if_pos a
      have g : edge G x u=1 := if_pos c
      have use : ∀ L : List Arc, u∈L → 1≤walks (edge G) L z x := by
        intro L l
        have e := sumMember L u (fun v => edge G z v*edge G x v) l
        simp only [f,g] at e
        exact e
      rcases List.mem_append.mp hu with l|l
      · have := use d.A l
        omega
      · have := use d.I l
        omega

theorem required (d : Frame G) (z : Arc) (hz : z∈d.S) :
    d.H.length+54 ≤ total d.S (cost d z) := by
  have base := demand d z hz
  have own : diff z z + 54 ≤ cost d z z := by
    unfold cost
    rw [diag _ _ _ (binary G z),diag _ _ _ (binary G z),d.liveS z hz,d.fixedS z hz]
    simp [diff]
  exact Nat.le_trans (Nat.add_le_add_right base 54)
    (boost d.S z (diff z) (cost d z) 54 hz (covered d z hz) own)

theorem identity (d : Frame G) :
    total d.S (fun z => total d.S (cost d z)) =
    total d.S (q d) + total d.A (fun u => q d u*q d u) +
      total d.I (fun u => q d u*q d u) := by
  have separate : ∀ z, total d.S (cost d z) =
      q d z + total d.S (walks (edge G) d.A z) + total d.S (walks (edge G) d.I z) := by
    intro z
    unfold cost
    rw [plus, plus]
    rw [sumEq d.S (edge G z) (fun x => edge G x z) (fun x _ => symm G z x)]
    rfl
  rw [sumEq d.S _ _ (fun z _ => separate z),plus,plus,twice,twice]
  rfl

theorem upperA (d : Frame G) :
    total d.A (fun u => q d u*q d u) + 3*(d.H.length*28) ≤ 4*(d.S.length*28) := by
  have z := sumLe d.A (fun u => q d u*q d u +3*b d u) (fun u => 4*q d u)
    (fun u h => (bounds d u h).2)
  rw [plus,scale,scale] at z
  unfold b q at *
  rw [count _ _ _ _ d.liveH,count _ _ _ _ d.liveS] at z
  exact z

theorem upperI (d : Frame G) :
    total d.I (fun u => q d u*q d u) ≤ d.S.length*26 := by
  have z := sumLe d.I (fun u => q d u*q d u) (q d) (by
    intro u h
    have := quiet d u h
    rcases show q d u=0 ∨ q d u=1 by omega with x|x <;> simp [x])
  exact Nat.le_trans z (Nat.le_of_eq (count _ _ _ _ d.fixedS))

theorem cap (d : Frame G) : d.H.length≤22 := by
  have e := d.hEven
  apply Classical.byContradiction
  intro h
  obtain ⟨hh,ss,tight⟩ := bandTight d (by omega)
  have need := sumLe d.S (fun _ => d.H.length+54)
    (fun z => total d.S (cost d z)) (required d)
  rw [constant,identity,hh,ss] at need
  have one := sumLe d.S (q d) (fun _ => 1) (fun z hz => tight z (d.sB z hz))
  rw [constant,ss] at one
  have a := upperA d
  have i := upperI d
  rw [ss,hh] at a
  rw [ss] at i
  omega

-- Unordered pair budget with diagonal returns removed.
theorem shortfall (pairs direct via : Nat) (rows : 384≤pairs)
    (directCap : 2*direct≤32) (pathCap : 2*via≤3*(28*32-28*24)) :
    direct+via+32≤pairs := by omega
end Capacity909

#print axioms Capacity909.boost
#print axioms Capacity909.covered
#print axioms Capacity909.required
#print axioms Capacity909.identity
#print axioms Capacity909.upperA
#print axioms Capacity909.upperI
#print axioms Capacity909.cap
#print axioms Capacity909.shortfall
