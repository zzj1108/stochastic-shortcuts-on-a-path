import Packing
set_option autoImplicit false
set_option maxHeartbeats 3500000
noncomputable section
namespace Ends
open PathLaw Shortcuts Shortcuts.Spectrum Filter Topology
variable {n h : ℕ} {t : ℝ} {f : Frame n t} {j : Row} {z w : ℤ}

open Sieve Finset
open scoped Classical
private def mark (h : ℕ) := if ∃ z w : ℤ, Pell.norm z w=8*(h:ℤ)+1 then 8*h+1 else 8*h-1

private theorem mark_bounds (h : ℕ) : 8*h≤mark h+1 ∧ mark h≤8*h+1 := by
  unfold mark;split <;> omega

private theorem mark_norm (a : admits h) : ∃ z w : ℤ, Pell.norm z w=(mark h:ℤ) := by
  obtain ⟨p,z,w,_,_,e⟩ := a
  unfold mark
  split
  · next r => obtain ⟨i,j,k⟩ := r;exact ⟨i,j,by omega⟩
  · next r => have t := e.resolve_left (fun l => r ⟨z,w,l⟩);exact ⟨z,w,by omega⟩

def levels (n : ℕ) := (Icc 1 n).filter fun h : ℕ => limitAt (K*h)

theorem density : Tendsto (fun n : ℕ => ((levels n).card:ℝ)/n) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  obtain ⟨b,hb⟩ := scarcity (show 0<ε/9 by positivity)
  filter_upwards [eventually_ge_atTop (b+1)] with n hn
  have np : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have ok : protects ((levels n).image mark) (9*n) := by
    intro i u
    obtain ⟨h,v,rfl⟩ := mem_image.mp u
    obtain ⟨r,w⟩ := mem_filter.mp v
    have ht := mem_Icc.mp r
    have e := mark_bounds h
    refine ⟨by omega,by omega,?_⟩
    intro p hp d
    obtain ⟨x,y,f⟩ := mark_norm ((level h).mp w)
    have g := nonsquare hp x y (by rw [f];exact_mod_cast d)
    rw [f] at g;exact_mod_cast g
  have inj : Function.Injective mark := by
    intro x y hxy
    have a := mark_bounds x;have c := mark_bounds y;omega
  have m := hb (9*n) (by omega) _ ok
  rw [card_image_of_injective _ inj,Nat.cast_mul,Nat.cast_ofNat] at m
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity),div_lt_iff₀ np]
  linarith only [m]

theorem unbounded_levels (N : ℕ) : ∃ h : ℕ, N<h ∧ limitAt (K*h) := by
  let m := N+1
  refine ⟨2*m*m+m,by omega,realized ⟨by omega,4*(m:ℤ)+1,0,by omega,le_rfl,Or.inl ?_⟩⟩
  unfold Pell.norm;push_cast;ring

theorem lower_endpoint : limitAt K ∧ ∀ ε : ℝ, 0<ε → ∃ N : ℕ, ∀ n : ℕ, N≤n →
    ∀ p, Threshold n p → K-ε<(n:ℝ)^2*p := by
  constructor
  · simpa using first_gap.1 1 le_rfl (by decide)
  intro ε he
  obtain ⟨m,hm⟩ := exists_nat_gt (max ((bound:ℝ)*K) (600/ε))
  refine ⟨m+bound,fun n hn p hp => ?_⟩
  rw [threshold_unique hp (ready (by omega)).2.2.2]
  change K-ε<W n
  by_cases hi : K<W n
  · linarith
  have mn : (m:ℝ)≤n := by exact_mod_cast (show m≤n by omega)
  have r := max_lt_iff.mp (hm.trans_le mn)
  obtain ⟨h,_,_,_,u,c⟩ := close_fwd (by omega) ((mul_le_mul_of_nonneg_left
    (le_of_not_gt hi) (Nat.cast_nonneg (α:=ℝ) bound)).trans r.1.le)
  have hh : 1≤(h:ℝ) := by exact_mod_cast u.pos
  have h1 : (h:ℝ)=1 := by
    by_contra ne
    have lt : 2≤(h:ℝ) := by
      have hw : h≠1 := by exact_mod_cast ne
      have ht := u.pos;exact_mod_cast (show 2≤h by omega)
    linarith only [abs_lt.mp c.err.2.1,hi,mul_le_mul_of_nonneg_left lt
      (show 0≤K by linarith [scale.1]),scale.1]
  have b := c.err.1
  rw [h1,mul_one,mul_one] at b
  have x : |W n-K|<ε := lt_of_mul_lt_mul_left (b.trans_lt ((div_lt_iff₀ he).mp r.2)) (Nat.cast_nonneg n)
  linarith only [abs_lt.mp x]

#print axioms density
#print axioms unbounded_levels
#print axioms lower_endpoint
end Ends
