import Coefficients
import Density
set_option autoImplicit false
set_option maxHeartbeats 3500000
noncomputable section
namespace Ends
open PathLaw Shortcuts Shortcuts.Spectrum Filter Topology
variable {n h : ℕ} {t : ℝ} {f : Frame n t} {j : Row} {z w : ℤ}

variable {m J : ℕ} {x y : ℤ}

theorem subsequences (y : ℝ) :
    (∃ a : ℕ → ℕ, StrictMono a ∧ Tendsto (W ∘ a) atTop (𝓝 y)) ↔ limitAt y := by
  constructor
  · rintro ⟨a,s,t⟩ ε he N
    obtain ⟨k,g⟩ := eventually_atTop.1 (Metric.tendsto_nhds.mp t ε he)
    let m := k+N+bound
    have h : m≤a m := s.id_le m
    refine ⟨a m,by unfold m at *;omega,_,(ready (n:=a m) (by unfold m at *;omega)).2.2.2,?_⟩
    have u := g m (by unfold m;omega)
    rw [Real.dist_eq] at u; exact u
  · intro hy
    apply TopologicalSpace.FirstCountableTopology.tendsto_subseq
    rw [mapClusterPt_iff_frequently]
    intro S hS
    obtain ⟨ε,he,v⟩ := Metric.mem_nhds_iff.mp hS
    rw [frequently_atTop]
    intro N
    obtain ⟨n,r,p,hp,u⟩ := hy ε he (N+bound)
    rw [threshold_unique hp (ready (by omega)).2.2.2] at u
    exact ⟨n,by omega,v (Metric.mem_ball.mpr (by rw [Real.dist_eq];exact u))⟩

theorem theoremA (y : ℝ) :
    (∃ a : ℕ → ℕ, StrictMono a ∧ Tendsto (W ∘ a) atTop (𝓝 y)) ↔
    ∃ h : ℕ, 0<h ∧ 0<minusCount h+plusCount h ∧ y=K*h := by
  rw [subsequences,spectrum]
  constructor
  · rintro ⟨h,a,q⟩
    exact ⟨h,a.1,(reduced_level a.1).mp (realized a),q⟩
  · rintro ⟨h,a,b,q⟩
    exact ⟨h,(level h).mp ((reduced_level a).mpr b),q⟩

theorem liminf_exact : liminf W atTop=K := by
  rw [liminf_eq]
  let S := {y : ℝ | ∀ᶠ n in atTop, y≤W n}
  change sSup S=K
  have lo (ε : ℝ) (e : 0<ε) : K-ε ∈ S := by
    obtain ⟨m,g⟩ := lower_endpoint.2 ε e
    change ∀ᶠ n in atTop, K-ε≤W n
    filter_upwards [eventually_ge_atTop (m+bound)] with n hn
    exact (g n (by omega) _ (ready (by omega)).2.2.2).le
  have up : ∀ y ∈ S, y≤K := by
    intro y h
    obtain ⟨m,g⟩ := eventually_atTop.1 h
    by_contra! e
    obtain ⟨n,hn,p,hp,l⟩ := lower_endpoint.1 (y-K) (by linarith) (m+bound)
    rw [threshold_unique hp (ready (by omega)).2.2.2] at l
    change |W n-K|<y-K at l
    linarith only [g n (by omega),abs_lt.mp l]
  apply le_antisymm (csSup_le ⟨_,lo 1 zero_lt_one⟩ up)
  by_contra! r
  have v := le_csSup (show BddAbove S from ⟨K,fun y h => up y h⟩)
    (lo ((K-sSup S)/2) (by linarith))
  linarith

#print axioms theoremA
#print axioms liminf_exact
end Ends
