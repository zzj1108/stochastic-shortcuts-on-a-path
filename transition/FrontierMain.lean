import Cap24
set_option autoImplicit false
set_option maxHeartbeats 6000000
namespace LimitPath
noncomputable section
variable {a b c x y z t p r : ℝ} {u v : Trio}
variable {h q s d : ℝ} {i j k : Fin 3}

open Filter Topology
def frontier24 (s : ℝ) := (aa+bb)/2*(max 0 (V-s))^2
def bestValue24 (p : ℝ) := sInf ((fun v=>energy v p) '' (box 3))
def capValue24 (p r : ℝ) := sInf ((fun v=>energy v p) '' (Cap24 r))
def threeValue24 (p : ℝ) := sInf ((fun v=>energy v p) '' {u : Trio | u∈box 3 ∧ Three23 u})

theorem cap_val24 (h0 : BestCap24 u p r) : capValue24 p r=energy u p := by
  have t0 : IsLeast ((fun v=>energy v p) '' Cap24 r) (energy u p) := by
    refine ⟨⟨u,h0.1,rfl⟩,?_⟩
    rintro _ ⟨v,g,rfl⟩
    exact h0.2 v g
  exact t0.csInf_eq

theorem best_val24 (h0 : Best u p) : bestValue24 p=energy u p := by
  have t0 : IsLeast ((fun v=>energy v p) '' box 3) (energy u p) := by
    refine ⟨⟨u,h0.1,rfl⟩,?_⟩
    rintro _ ⟨v,g,rfl⟩
    exact h0.2 v g
  exact t0.csInf_eq

theorem three_val24 (p : ℝ) : threeValue24 p=capValue24 p 0 := by
  have k0 : {u : Trio | u∈box 3 ∧ Three23 u}=Cap24 0 := by
    ext u
    exact ⟨fun h0=>⟨h0.1,(three_zero24 h0.1).mp h0.2⟩,
      fun h0=>⟨h0.1,(three_zero24 h0.1).mpr h0.2⟩⟩
  unfold threeValue24 capValue24
  rw [k0]

theorem coeff24 : frontier24 0=W/4 ∧ W/4=(148-103*Real.sqrt 2)/28 ∧
    V=(11*Real.sqrt 2-12)/7 := by
  refine ⟨?_,?_,?_⟩
  · rw [frontier24,sub_zero,max_eq_right param.2.2.2.2.1.le,constant_W];ring
  · unfold W τ;ring
  · unfold V τ;ring

theorem price_scale24 (hp : 0≤p) (s : ℝ) :
    price24 p (s*p)=frontier24 s*p^3 := by
  unfold price24 frontier24
  rw [← sub_mul,show max 0 ((V-s)*p)=max 0 (V-s)*p by
    rw [max_mul_of_nonneg _ _ hp,zero_mul]]
  ring

theorem frontier_bound24 (hp : SmallP p) (g : 0≤s) :
    |(capValue24 p (s*p)-bestValue24 p)/p^3-frontier24 s|≤8000000*p := by
  obtain ⟨u,hu⟩:=cap_exists24 p (mul_nonneg g hp.1.le)
  obtain ⟨v,hv⟩:=best_exists 3 p
  have k0:=cap_gap24 hp (mul_nonneg g hp.1.le) hu hv
  have z:=pow_pos hp.1 3
  rw [price_scale24 hp.1.le] at k0
  rw [cap_val24 hu,best_val24 hv,div_sub' z.ne',abs_div,abs_of_pos z,div_le_iff₀ z,
    mul_comm (p^3) (frontier24 s)]
  linarith only [k0]

theorem frontier_limit24 (g : 0≤s) :
    Tendsto (fun p : ℝ=>(capValue24 p (s*p)-bestValue24 p)/p^3) (𝓝[>] 0) (𝓝 (frontier24 s)) := by
  have t0 : Tendsto (fun p : ℝ=>8000000*p) (𝓝[>] 0) (𝓝 0) := by
    have w : ContinuousWithinAt (fun p : ℝ=>8000000*p) (Set.Ioi 0) 0 :=
      (continuous_const.mul continuous_id).continuousWithinAt
    simpa only [ContinuousWithinAt,mul_zero] using w
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun j=>dist_nonneg) ?_ t0
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (show (0:ℝ)<1/1000 by norm_num))] with j hj hk
  rw [Real.dist_eq]
  exact frontier_bound24 ⟨hj,le_of_lt hk⟩ g

theorem three_limit24 :
    Tendsto (fun p : ℝ=>(threeValue24 p-bestValue24 p)/p^3)
      (𝓝[>] 0) (𝓝 ((148-103*Real.sqrt 2)/28)) := by
  simpa only [zero_mul,three_val24,coeff24.1,coeff24.2.1] using frontier_limit24 (s:=0) le_rfl

#print axioms three_val24
#print axioms coeff24
#print axioms frontier_bound24
#print axioms frontier_limit24
#print axioms three_limit24
end
end LimitPath
