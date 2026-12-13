import Stability
import Thresholds
set_option autoImplicit false
namespace Shortcuts

private theorem zeros {α : Type} (l : List α) : (l.map (fun _ => (0 : Nat))).sum=0 := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [ih]

theorem baseTotalBound (n : Nat) : total (@pathDist n) ≤ n*(n*n) := by
  have bound : ∀ x y : Fin n, pathDist x y ≤ (fun _ _ => 0) x y + n := by
    intro x y
    have := x.isLt
    have := y.isLt
    unfold pathDist
    omega
  have zero : total (fun (_ _ : Fin n) => 0) = 0 := by simp [total,zeros]
  simpa only [zero,Nat.zero_add] using totalShift (@pathDist n) (fun _ _ => 0) n bound

-- Given an initial, lexicographically best profile, no competitor can beat it
-- while on*W(path) <= off. This weaker uniform bound needs no asymptotic inputs.
theorem uniform_initial {n : Nat} (init : Profile) (e f : Chord n) (on off : Nat)
    (best : (profile e f).solo ≤ init.solo)
    (bestTie : (profile e f).solo=init.solo → (profile e f).joint≤init.joint)
    (small : on * total (@pathDist n) ≤ off) :
    score (profile e f) on off ≤ score init on off := by
  let s := profile e f
  change score s on off ≤ score init on off
  by_cases tie : s.solo=init.solo
  · exact boundScore s init on off best (bestTie tie)
  · by_cases j : s.joint≤init.joint
    · exact boundScore s init on off best j
    · let loss := init.solo-s.solo
      let gain := s.joint-init.joint
      have a : init.solo=s.solo+loss := by dsimp [loss,s] at *; omega
      have b : s.joint=init.joint+gain := by dsimp only [gain]; omega
      have wide : s.joint≤total (@pathDist n) := Nat.sub_le _ _
      have pos : 1≤loss := by dsimp [loss,s] at *; omega
      have upper : gain≤total (@pathDist n) := by dsimp only [gain]; omega
      apply (crossover init s loss gain on off a b).2.mpr
      calc
        on*gain ≤ on*total (@pathDist n) := Nat.mul_le_mul_left on upper
        _ ≤ off := small
        _ = off*1 := (Nat.mul_one _).symm
        _ ≤ off*loss := Nat.mul_le_mul_left off pos

theorem uniform_cubic {n : Nat} (init : Profile) (e f : Chord n) (on off : Nat)
    (best : (profile e f).solo ≤ init.solo)
    (bestTie : (profile e f).solo=init.solo → (profile e f).joint≤init.joint)
    (small : on*(n*(n*n))≤off) : score (profile e f) on off≤score init on off := by
  exact uniform_initial init e f on off best bestTie
    (Nat.le_trans (Nat.mul_le_mul_left on (baseTotalBound n)) small)

#print axioms uniform_initial
#print axioms uniform_cubic
end Shortcuts
