import ScoreBridge
import JointEstimate
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace PathLaw
open Shortcuts Shortcuts.Spectrum
namespace Frame
variable {n : ℕ} {t : ℝ} (f : Frame n t)
theorem estimate (e d : Chord n) (v : valid e d=true) (a : f.Near e) (b : f.Near d)
    {p : ℝ} (hp : 0≤p) (hp' : p≤1) (cap : n*p≤(upperConstant:ℝ)) :
    |actual n t (profile e d) p-proxy ((n:ℤ)%2) (f.tag e d) t (n*p)|≤error/n := by
  let V := vol f.l f.m f.right e.1.val e.2.val d.1.val d.2.val
  let s := profile e d
  have e₀ : 4*s.joint≤2*s.solo+V+charge rad n ∧ 2*s.solo+V≤4*s.joint+charge rad n :=
    joint_estimate e.1 e.2 d.1 d.2 f.shape a.1 b.1 a.2 b.2 f.room.1
  have e₁ : 4*(s.joint:ℝ)≤2*s.solo+V+charge rad n ∧
      2*(s.solo:ℝ)+V≤4*s.joint+charge rad n := by exact_mod_cast e₀
  have e₂ : (charge rad n:ℝ)=bill*n := by unfold charge bill;push_cast;ring
  rw [e₂] at e₁
  obtain ⟨h,g,_⟩ := (valid_iff ..).mp v
  have e₃ : |(V:ℝ)-coeff*(n:ℝ)^2*G (f.tag e d)|≤volError*n := f.volume_bound e d h g a b
  obtain ⟨es,ub⟩ := f.profile_bound e d v a b
  have hn : 0<n := by have u := f.form;omega
  apply scales hn hp hp' cap es ub
  change |4*(s.joint:ℝ)-2*s.solo-coeff*(n:ℝ)^2*G (f.tag e d)|≤Cjoint*n
  rw [abs_le] at e₃ ⊢
  unfold Cjoint
  constructor <;> linarith only [e₁.1,e₁.2,e₃.1,e₃.2]

theorem compare (e d g j : Chord n) (v : valid e d=true) (a : f.Near e) (b : f.Near d)
    (w : valid g j=true) (c : f.Near g) (h : f.Near j)
    {p : ℝ} (hp : 0≤p) (hp' : p≤1) (cap : n*p≤(upperConstant:ℝ))
    (win : line (profile g j) p≤line (profile e d) p) :
    proxy ((n:ℤ)%2) (f.tag e d) t (n*p) ≤ proxy ((n:ℤ)%2) (f.tag g j) t (n*p)+2*(error/n) := by
  have x := abs_le.mp (f.estimate e d v a b hp hp' cap)
  have y := abs_le.mp (f.estimate g j w c h hp hp' cap)
  have z : actual n t (profile e d) p ≤ actual n t (profile g j) p := by
    unfold actual
    have rr : 0<R := by linarith [rb.1]
    exact div_le_div_of_nonneg_right (by linarith only [win]) (by positivity)
  linarith only [x.1,y.2,z]
#print axioms estimate
end Frame
end PathLaw
