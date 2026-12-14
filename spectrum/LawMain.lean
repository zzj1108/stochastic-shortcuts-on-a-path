import ExampleCert
import FullLaw
import SmallLaw
import ShortcutSpectrum
import ResultBridge

#check PathLaw.first_envelope
#check PathLaw.joint_estimate
#check PathLaw.graph_approx
#check PathLaw.correct
#check PathLaw.graph_distribution
#check PathLaw.jump_size
#print axioms PathLaw.first_envelope
#print axioms PathLaw.joint_estimate
#print axioms PathLaw.graph_approx
#print axioms PathLaw.correct
#print axioms PathLaw.graph_distribution
#print axioms PathLaw.jump_size
open Filter Topology
namespace PathLaw
theorem graph_lower_tail {y : ℝ} (lo : 0≤y) (hi : y≤R) :
    Tendsto (paired (scaled probability false) (scaled probability true) y)
      atTop (𝓝 (y/tailConstant)) := by
  rw [←small_cdf lo hi]
  exact graph_distribution (by unfold atom;linarith [rb.1])
#print axioms graph_lower_tail
end PathLaw

namespace PathLaw
theorem full_lower_tail {y : ℝ} (lo : 0≤y) (hi : y≤R) :
    Tendsto (empirical probability y) atTop (𝓝 (y/tailConstant)) := by
  rw [←small_cdf lo hi]
  exact path_law probability correct (by unfold atom;linarith [rb.1])

theorem sparse_probability {α c : ℝ} (ha : 1<α) (hb : α<2) (hc : 0<c) :
    Tendsto (fun n : ℕ => (tally probability α c n:ℝ)/(n:ℝ)^(2-α))
      atTop (𝓝 (c/((10+7*Real.sqrt 2)*(2-α)))) :=
  shrinking_targets probability correct ha hb hc

#check path_law
#check full_lower_tail
#check shrinking_targets
#check shrinking_band
#print axioms path_law
#print axioms full_lower_tail
#print axioms shrinking_targets
#print axioms shrinking_band
#print axioms sparse_probability
end PathLaw

namespace PathLaw
theorem limiting_atom :
    (∀ ε : ℝ, 0<ε →
      Tendsto (fun N => empirical probability (atom+ε) N - empirical probability (atom-ε) N)
        atTop (𝓝 (cdf (atom+ε)-cdf (atom-ε)))) ∧
    Tendsto (fun ε => cdf (atom+ε)-cdf (atom-ε)) (𝓝[>] (0:ℝ)) (𝓝 sizeMass) := by
  constructor
  · intro ε he
    exact (path_law probability correct (y:=atom+ε) (by linarith)).sub
      (path_law probability correct (y:=atom-ε) (by linarith))
  · have z : Tendsto (fun e : ℝ => e) (𝓝[>] (0:ℝ)) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have a : Tendsto (fun e : ℝ => atom+e) (𝓝[>] (0:ℝ)) (𝓝[>] atom) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨by simpa using z.const_add atom,?_⟩
      filter_upwards [self_mem_nhdsWithin] with e he
      exact Set.mem_Ioi.mpr (lt_add_of_pos_right _ (Set.mem_Ioi.mp he))
    have b : Tendsto (fun e : ℝ => atom-e) (𝓝[>] (0:ℝ)) (𝓝[≤] atom) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨by simpa using (tendsto_const_nhds (x:=atom)).sub z,?_⟩
      filter_upwards [self_mem_nhdsWithin] with e he
      exact Set.mem_Iic.mpr (sub_le_self _ (Set.mem_Ioi.mp he).le)
    have w := (jump_size.2.1.comp a).sub (jump_size.1.comp b)
    rw [add_sub_cancel_left] at w
    exact w
#check limiting_atom
#print axioms limiting_atom
end PathLaw

namespace Shortcuts.Spectrum
theorem example_2858 : Threshold 2858 (3/72523) := by
  have h := SmallExample.at2858 (n:=2858) (by decide)
  exact ⟨_,_,6,145040,h,by norm_num⟩
#check example_2858
#print axioms example_2858
end Shortcuts.Spectrum

namespace Shortcuts.Spectrum
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000

/-- The four availability outcomes have the two Bernoulli product weights. -/
def expectedGain {n : ℕ} (e f : Chord n) (x : ℝ) : ℝ :=
  (1-x)*(1-x)*0 + x*(1-x)*chordGain e + (1-x)*x*chordGain f +
    x*x*(profile e f).joint

theorem expected_line {n : ℕ} (e f : Chord n) (x : ℝ) :
    expectedGain e f x = x * line (profile e f) x := by
  unfold expectedGain line
  rw [singles]
  push_cast
  ring

/-- Global optimality up to the first transition, in the four-state model. -/
theorem expected_switch {n : ℕ} {p : ℝ} (h : Threshold n p) :
    0<p ∧ p<1 ∧ ∃ e f u v : Chord n, valid e f=true ∧ valid u v=true ∧
      Initial n (profile e f) ∧
      (∀ i j : Chord n, valid i j=true → ∀ x : ℝ, 0≤x → x≤p →
        expectedGain i j x ≤ expectedGain e f x) ∧
      expectedGain e f p = expectedGain u v p ∧
      (∀ x : ℝ, p<x → x≤1 → expectedGain e f x < expectedGain u v x) := by
  obtain ⟨hp,hu,a,b,ia,fb,ma,eq,gt⟩ := real_transition h
  obtain ⟨e,f,hef,he⟩ := ia.attained
  obtain ⟨u,v,huv,hv⟩ := fb
  subst a
  subst b
  refine ⟨hp,hu,e,f,u,v,hef,huv,ia,?_,?_,?_⟩
  · intro i j hj x hx hxp
    rw [expected_line,expected_line]
    exact mul_le_mul_of_nonneg_left (ma _ ⟨i,j,hj,rfl⟩ x hx hxp) hx
  · rw [expected_line,expected_line,eq]
  · intro x hx _
    rw [expected_line,expected_line]
    exact mul_lt_mul_of_pos_left (gt x hx) (hp.trans hx)

/-- All strictly improving intersections with the initial line in equation (1). -/
def crossings (n : ℕ) (a : Profile) : Set ℝ :=
  {x | ∃ (b : Profile) (D J : ℕ), Feasible n b ∧ 0<D ∧ 0<J ∧
    a.solo=b.solo+D ∧ b.joint=a.joint+J ∧ x=(D:ℝ)/((D:ℝ)+J)}

private theorem cert_least {n L H : ℕ} {a b : Profile} (c : FirstCertificate n a b L H) :
    IsLeast (crossings n a) ((L:ℝ)/((L:ℝ)+H)) := by
  refine ⟨⟨b,L,H,c.attainB,c.positive.1,c.positive.2,c.soloDiff,c.jointDiff,rfl⟩,?_⟩
  rintro x ⟨z,D,J,⟨e,f,ef,rfl⟩,pd,pj,sd,jd,rfl⟩
  have bd := (crossover a (profile e f) D J L H sd jd).2.mp (c.envelope e f ef).2
  have lb : (0:ℝ)<L := by exact_mod_cast c.positive.1
  have db : (0:ℝ)<D := by exact_mod_cast pd
  have realBd : (L:ℝ)*J ≤ (H:ℝ)*D := by exact_mod_cast bd
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [realBd]

/-- The certificate and the literal minimum in equation (1) are equivalent. -/
theorem threshold_iff_minimum {n : ℕ} {p : ℝ} :
    Threshold n p ↔ ∃ a, Initial n a ∧ IsLeast (crossings n a) p := by
  constructor
  · rintro ⟨a,b,L,H,c,rfl⟩
    exact ⟨a,cert_initial c,cert_least c⟩
  · rintro ⟨a,ia,pm⟩
    obtain ⟨z,D,J,hz,_,hj,_,hJ,_⟩ := pm.1
    obtain ⟨b,L,H,c⟩ := first_exists ia ⟨z,hz,by omega⟩
    exact ⟨a,b,L,H,c,le_antisymm (pm.2 (cert_least c).1) ((cert_least c).2 pm.1)⟩

#check expected_switch
#check threshold_iff_minimum
#print axioms expected_line
#print axioms expected_switch
#print axioms threshold_iff_minimum
end
end Shortcuts.Spectrum
