import PolyDisk29
import Mathlib.Topology.MetricSpace.Contracting
set_option autoImplicit false
set_option maxHeartbeats 8000000
namespace LimitPath
noncomputable section
open Filter Topology

open scoped NNReal
variable {p : ℂ}

theorem closed_box29 : IsClosed {w | Box29 w} := by
  unfold Box29
  simp only [Set.setOf_and]
  repeat' first | apply IsClosed.inter | exact isClosed_le (by fun_prop) continuous_const

theorem disk_exists29 (hp : ‖p‖≤251/2000) :
    ∃ w, Box29 w ∧ diskMap29 p w=w := by
  let s : Set C4 := {w | Box29 w}
  have a : Set.MapsTo (diskMap29 p) s s := fun _ hw=>disk_maps29 hp hw
  have k : 31/4 * ‖p‖ ≤ 7781/8000 := by linarith
  have c : ContractingWith (⟨7781/8000,by norm_num⟩ : ℝ≥0) (a.restrict _ _ _) := by
    refine ⟨by change (7781/8000:ℝ)<1;norm_num,LipschitzWith.of_dist_le_mul ?_⟩
    intro u v
    change dist (diskMap29 p u.val) (diskMap29 p v.val) ≤ (7781/8000:ℝ)*dist u.val v.val
    rw [dist_eq_norm,dist_eq_norm]
    exact (disk_lip29 hp u.property v.property).trans (mul_le_mul_of_nonneg_right k (norm_nonneg _))
  obtain ⟨w,b,f,_⟩ := ContractingWith.exists_fixedPoint' closed_box29.isComplete a c
    (show (0:C4) ∈ s from disk_zero29) (edist_ne_top _ _)
  exact ⟨w,b,f⟩

def branch29 (p : ℂ) : C4 := by
  classical
  exact if hp : ‖p‖≤251/2000 then Classical.choose (disk_exists29 hp) else 0

theorem disk_spec29 (hp : ‖p‖≤251/2000) :
    Box29 (branch29 p) ∧ diskMap29 p (branch29 p)=branch29 p := by
  unfold branch29
  rw [dif_pos hp]
  exact Classical.choose_spec (disk_exists29 hp)

theorem disk_unique29 (hp : ‖p‖≤251/2000) {w : C4} (hw : Box29 w) (h : diskMap29 p w=w) :
    w=branch29 p := by
  have a:=disk_spec29 hp
  have b:=disk_lip29 hp hw a.1
  rw [h,a.2] at b
  by_contra e
  have t:=norm_sub_pos_iff.mpr e
  exact (not_lt.mpr b) (mul_lt_of_lt_one_left t (by linarith))

def orbit29 (n : ℕ) (p : ℂ) : C4 := Nat.rec (motive:=fun _=>C4) 0 (fun _ w => diskMap29 p w) n
theorem orbit_step29 (n : ℕ) (p : ℂ) :
    orbit29 (n+1) p=diskMap29 p (orbit29 n p) := rfl

theorem orbit_box29 (hp : ‖p‖≤251/2000) (n : ℕ) : Box29 (orbit29 n p) := by
  induction n with
  | zero => exact disk_zero29
  | succ _ h => exact disk_maps29 hp h

theorem orbit_error29 (hp : ‖p‖≤251/2000) (n : ℕ) :
    ‖orbit29 n p-branch29 p‖ ≤ 4*(31/4*‖p‖)^n := by
  obtain ⟨a,b⟩:=disk_spec29 hp
  induction n with
  | zero => simpa [orbit29] using box_norm29 a
  | succ n h =>
    have k:=disk_lip29 hp (orbit_box29 hp n) a
    rw [b,←orbit_step29] at k
    apply k.trans
    apply (mul_le_mul_of_nonneg_left h (show 0≤31/4*‖p‖ by positivity)).trans
    rw [pow_succ]; exact le_of_eq (by ring)

#print axioms disk_exists29
#print axioms disk_unique29
#print axioms orbit_error29
end
end LimitPath
