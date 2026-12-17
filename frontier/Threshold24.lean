import FrontierMain
set_option autoImplicit false
set_option maxHeartbeats 6000000
namespace LimitPath
noncomputable section
variable {a b c x y z t p r : ℝ} {u v : Trio}
variable {h q s d : ℝ} {i j k : Fin 3}

open Filter Topology
def Stable24 (p s b : ℝ) :=
  ∀ u∈box 3, energy u p≤bestValue24 p + b*p^3 → Four23 u (s*p)

theorem stable_iff24 (hp : 0<p) (hs : 0≤s) :
    Stable24 p s b ↔ b < (capValue24 p (s*p)-bestValue24 p)/p^3 := by
  obtain ⟨v,k0⟩:=cap_exists24 p (mul_nonneg hs hp.le)
  rw [cap_val24 k0,lt_div_iff₀ (pow_pos hp 3)]
  constructor
  · intro d0
    by_contra! g
    exact k0.1.2 (d0 v k0.1.1 (by linarith))
  · intro h0 u k1 l
    by_contra q0
    linarith only [h0,l,k0.2 u ⟨k1,q0⟩]

theorem stable24 (hp : SmallP p) (hs : 0≤s) (d0 : b+8000000*p<frontier24 s) :
    Stable24 p s b := by
  rw [stable_iff24 hp.1 hs]
  linarith only [d0,abs_le.mp (frontier_bound24 hp hs)]

theorem counter24 (hp : SmallP p) (hs : 0≤s) (d0 : frontier24 s+8000000*p≤b) :
    ∃ u∈box 3, ¬Four23 u (s*p) ∧ energy u p≤bestValue24 p+b*p^3 := by
  obtain ⟨v,k0⟩:=cap_exists24 p (mul_nonneg hs hp.1.le)
  refine ⟨v,k0.1.1,k0.1.2,?_⟩
  have t0 : (capValue24 p (s*p)-bestValue24 p)/p^3≤b:=by
    linarith only [d0,abs_le.mp (frontier_bound24 hp hs)]
  rw [cap_val24 k0,div_le_iff₀ (pow_pos hp.1 3)] at t0
  linarith only [t0]

theorem transition24 (hs : 0≤s) (hne : b≠frontier24 s) :
    ∀ᶠ p : ℝ in 𝓝[>] 0, Stable24 p s b ↔ b<frontier24 s := by
  rcases lt_or_gt_of_ne hne with g|g
  · filter_upwards [self_mem_nhdsWithin,(frontier_limit24 hs).eventually_const_lt g] with p hp h0
    exact iff_of_true ((stable_iff24 hp hs).mpr h0) g
  · filter_upwards [self_mem_nhdsWithin,(frontier_limit24 hs).eventually_lt_const g] with p hp h0
    rw [stable_iff24 hp hs]
    exact iff_of_false (not_lt.mpr h0.le) (not_lt.mpr g.le)

theorem saturation24 (g : V≤s) : frontier24 s=0 := by
  rw [frontier24,max_eq_left (sub_nonpos.mpr g)]
  ring

theorem interior_price24 (g : s≤V) :
    frontier24 s=(148-103*Real.sqrt 2)/28*(1-s/V)^2 := by
  have v:=param.2.2.2.2.1
  rw [frontier24,max_eq_right (sub_nonneg.mpr g),← coeff24.2.1,constant_W]
  field_simp
  ring

#print axioms stable24
#print axioms counter24
#print axioms transition24
#print axioms interior_price24
end
end LimitPath
