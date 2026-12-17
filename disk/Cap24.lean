import Trial24
set_option autoImplicit false
set_option maxHeartbeats 6000000
namespace LimitPath
noncomputable section
variable {a b c x y z t p r : ℝ} {u v : Trio}
variable {h q s d : ℝ} {i j k : Fin 3}

theorem cheap_local24 (hp : SmallP p) (v0 : u∈box 3) (k0 : energy u p≤refCost p) :
    Localized u p := by
  have l:=hp.1
  have n:=hp.2
  have t:= (lower_cost v0 ⟨l.le,by linarith⟩).1
  have a0 : 4/5≤(1-p)^2:=by nlinarith only [n,sq_nonneg p]
  have b0:=R_nn u
  have h0 : R u≤60*p := by
    by_contra! g
    have e : 0<R u:=by linarith
    linarith only [t,k0,mul_le_mul_of_nonneg_right a0 (show 0≤p*(R u)^2 by positivity),
      mul_lt_mul_of_pos_left g (mul_pos l e),mul_nonneg (pow_nonneg l.le 3) b0]
  refine ⟨v0,fun i=>?_⟩
  unfold R at h0
  have h1 : i=0 ∨ i=1 ∨ i=2:=by omega
  rcases h1 with rfl|rfl|rfl <;> linarith only [h0,rad_nn (u 0),rad_nn (u 1),rad_nn (u 2)]

theorem spaced24 (hp : SmallP p) (h0 : Localized u p) (l : r≤V*p) (i j : Fin 3) :
    (u i).1+r<(u j).2 := by
  have t:=abs_le.mp (rad_end (h0.2 i)).1
  have s0:=abs_le.mp (rad_end (h0.2 j)).2
  linarith only [t,s0,hp.2,basic,l,mul_le_of_le_one_left hp.1.le param.2.2.2.2.2]

theorem cap_lower24 (hp : SmallP p) (z : 0≤r) (g : ¬Four23 u r) (l : Localized u p) :
    price24 p r≤excess u p := by
  rcases le_total r (V*p) with w|w
  · exact pair_lower24 hp.1.le z (near_pair24 g (spaced24 hp l w))
  · rw [price24,max_eq_left (sub_nonpos.mpr w)]
    simpa using min_excess u hp.1.le

theorem price_max24 (hp : SmallP p) (z : 0≤r) : price24 p r≤W*p^3 := by
  have g:=mul_nonneg param.2.2.2.2.1.le hp.1.le
  have d0:=max_le g (show V*p-r≤V*p by linarith)
  have y0:=pow_le_pow_left₀ (le_max_left 0 _) d0 2
  have a0 : 0≤aa+bb:=by linarith only [param.1,param.2.2.1]
  rw [price24,constant_W]
  linarith only [mul_le_mul_of_nonneg_left y0 (mul_nonneg hp.1.le a0),
    mul_nonneg (mul_nonneg hp.1.le a0) (sq_nonneg (V*p))]

theorem all_lower24 (hp : SmallP p) (z : 0≤r) (h0 : u∈Cap24 r) :
    refCost p-W*p^3+price24 p r-4000000*p^4≤energy u p := by
  rcases le_total (energy u p) (refCost p) with g|g
  · have l:=cheap_local24 hp h0.1 g
    have d0:=cap_lower24 hp z h0.2 l
    unfold excess at d0
    linarith only [d0,abs_le.mp (scaled_error hp l)]
  · linarith only [g,price_max24 hp z,show 0≤p^4 by positivity]

theorem cap_error24 (hp : SmallP p) (z : 0≤r) (h0 : BestCap24 u p r) :
    |energy u p-(refCost p-W*p^3+price24 p r)|≤4000000*p^4 := by
  obtain ⟨v,t0,l,k0⟩:=realize24 hp z
  unfold excess at k0
  rw [abs_le]
  constructor
  · linarith only [all_lower24 hp z h0.1]
  · linarith only [h0.2 v t0,k0,abs_le.mp (scaled_error hp l)]

theorem cap_gap24 (hp : SmallP p) (z : 0≤r) (h0 : BestCap24 u p r) (k0 : Best v p) :
    |energy u p-energy v p-price24 p r|≤8000000*p^4 := by
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp (cap_error24 hp z h0),abs_le.mp (optimized hp k0).1]

#print axioms all_lower24
#print axioms cap_gap24
end
end LimitPath
