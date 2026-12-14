import Orders
set_option autoImplicit false
set_option maxHeartbeats 1500000
open Filter Topology
noncomputable section
namespace Shortcuts.Spectrum

private theorem diverges {r : ℝ} (hr : 0<r) (x : ℝ) :
    ∃ N : ℕ, ∀ n : ℕ, N≤n → x<(n:ℝ)^r := by
  have h : Tendsto (fun n : ℕ => (n:ℝ)^r) atTop atTop :=
    (tendsto_rpow_atTop hr).comp tendsto_natCast_atTop_atTop
  exact eventually_atTop.1 (h.eventually (eventually_gt_atTop x))

theorem necessary {α : ℝ} (h : Occurs α) : 1≤α ∧ α≤2 := by
  obtain ⟨A,B,ha,occ⟩ := h
  have cutoff : 1 ≤ sizeCut := by decide
  constructor
  · by_contra! lt
    obtain ⟨N,g⟩ := diverges (sub_pos.mpr lt) ((upperConstant:ℝ)/A)
    obtain ⟨n,hn,p,hp,hlo,_⟩ := occ (max sizeCut N)
    obtain ⟨u,v⟩ := max_le_iff.mp hn
    have pos : 0<(n:ℝ) := by exact_mod_cast (show 0<n from le_trans cutoff u)
    have high := (div_lt_iff₀ ha).mp (g n v)
    have cmp := mul_le_mul_of_nonneg_left hlo (Real.rpow_pos_of_pos pos (1-α)).le
    rw [←mul_assoc,←Real.rpow_add pos,sub_add_cancel,Real.rpow_one] at cmp
    exact (not_lt_of_ge (le_trans cmp (uniform u hp).2)) high
  · by_contra! lt
    obtain ⟨N,g⟩ := diverges (sub_pos.mpr lt) (B/(1/36001))
    obtain ⟨n,hn,p,hp,_,hh⟩ := occ (max sizeCut N)
    obtain ⟨u,v⟩ := max_le_iff.mp hn
    have pos : 0<(n:ℝ) := by exact_mod_cast (show 0<n from le_trans cutoff u)
    have high := (div_lt_iff₀ (by norm_num : (0:ℝ)<1/36001)).mp (g n v)
    have cmp := mul_le_mul_of_nonneg_left (uniform u hp).1 (Real.rpow_pos_of_pos pos (α-2)).le
    rw [←mul_assoc,←Real.rpow_two,←Real.rpow_add pos,sub_add_cancel] at cmp
    exact (not_lt_of_ge (le_trans cmp hh)) high

theorem spectrum (α : ℝ) : Occurs α ↔ 1≤α ∧ α≤2 := by
  refine ⟨necessary,?_⟩
  rintro ⟨l,r⟩
  rcases l.eq_or_lt with h|h
  · rw [←h]
    exact at_one
  rcases r.eq_or_lt with g|g
  · rw [g]
    exact at_two
  exact interior h g

#print axioms spectrum
#print axioms prescribed_limit
end Shortcuts.Spectrum
