import Finite20
set_option autoImplicit false
set_option maxHeartbeats 16000000
namespace LimitPath
noncomputable section
variable {p q r e : ℝ} {w u : Trio} {n : ℕ} {v : Plan n 3}

theorem sharp_order20 (hp : prob16 p) (hr : prob16 r) (x : Best w p) (y : Best u r) :
 r*((r-p)^2/400) ≤ energy w r-energy u r ∧
 energy w r-energy u r ≤ 7*r*(r-p)^2 := by
 exact ⟨by linarith only [anchor_loss20 hp (prob20 hr) (by linarith [hr.1]) x y],
   by linarith only [upper20 hp hr x y]⟩

theorem vary20 (x : w∈box 3) (y : u∈box 3) (hp : Prob p) (hq : Prob q) :
 curve (S w-S u) (T w-T u) (U w-U u) p - curve (S w-S u) (T w-T u) (U w-U u) q
 ≤ 24*|q-p| := by
 rcases le_total q p with h|h
 · rw [abs_of_nonpos (sub_nonpos.mpr h)]
   linarith only [lipschitz20 w u hq hp h,
     mul_le_mul_of_nonneg_left (travel_cost20 x y) (sub_nonneg.mpr h)]
 · rw [abs_of_nonneg (sub_nonneg.mpr h)]
   have z:=lipschitz20 u w hp hq h
   unfold curve at z ⊢
   linarith only [z,mul_le_mul_of_nonneg_left (travel_cost20 y x) (sub_nonneg.mpr h)]

theorem move_near20 (hp : Prob p) (hq : Prob q) (l : 0<q) (x : Near20 w q e) :
 Near20 w p (e+24*|q-p|) := by
 refine ⟨x.1,fun u hu=>?_⟩
 have t : curve (S w-S u) (T w-T u) (U w-U u) q ≤ e := by
   apply le_of_mul_le_mul_left _ l
   rw [← profile]
   linarith only [x.2 u hu]
 have b:=vary20 x.1 hu hp hq
 linarith only [profile w u p,mul_le_mul_of_nonneg_left t hp.1,
    mul_le_mul_of_nonneg_left b hp.1]

/-- The observed anchor can approach the closed band from either side. -/
theorem off_band20 (hn : 5≤n) (hp : prob16 p)
 (hq : Prob q) (hr : Prob r) (k : 0<q) (l : 0<r)
 (x : Near v q 0) (y : Near v r 0) :
 (r-p)^2 ≤ 3000000*(45/(n:ℝ)+24*|q-p|) := by
 have lift (t : ℝ) (ht : Prob t) (a : Near v t 0) : Near20 (draw v) t (45/(n:ℝ)) := by
   simpa only [add_zero] using free_grid20 (e:=0) hn ht (by simpa only [mul_zero] using a : Near v t (t*0))
 have m:=move_near20 (prob20 hp) hq k (lift q hq x)
 by_cases g : 45/(n:ℝ)+24*|q-p|≤1/5000000
 · linarith only [robust20 hp hr l m g (lift r hr y),abs_nonneg (q-p),
     show 0≤45/(n:ℝ) by positivity]
 have b : (r-p)^2 ≤ (19/25:ℝ)^2 := by
   rw [← sq_abs (r-p)]
   apply pow_le_pow_left₀ (abs_nonneg _)
   rw [abs_le]
   constructor <;> linarith only [hp.1,hp.2,hr.1,hr.2,l]
 linarith only [b,not_le.mp g]

open Filter Topology
theorem endpoint_limit20 {N : ℕ → ℕ} {Q R : ℕ → ℝ} {V : ∀ i, Plan (N i) 3}
 (hn : Tendsto N atTop atTop) (hp : prob16 p) (hq : Tendsto Q atTop (𝓝 p))
 (h : ∀ i, 0<Q i ∧ Q i≤1 ∧ 0<R i ∧ R i≤1)
 (x : ∀ i, Near (V i) (Q i) 0) (y : ∀ i, Near (V i) (R i) 0) :
 Tendsto R atTop (𝓝 p) := by
 have m : Tendsto (fun i=>45/(N i:ℝ)) atTop (𝓝 0) := by
   simpa using (vanish hn (tendsto_const_nhds (x:=(45:ℝ))))
 have b : Tendsto (fun i=>3000000*(45/(N i:ℝ)+24*|Q i-p|)) atTop (𝓝 0) := by
   simpa using (m.add ((hq.sub_const p).abs.const_mul 24)).const_mul 3000000
 rw [Metric.tendsto_nhds]
 intro t ht
 filter_upwards [hn.eventually (eventually_ge_atTop 5),
   b.eventually (gt_mem_nhds (show 0<t^2 by positivity))] with i hi hu
 obtain ⟨a,c,d,f⟩:=h i
 have g:=off_band20 hi hp ⟨a.le,c⟩ ⟨d.le,f⟩ a d (x i) (y i)
 rw [Real.dist_eq]
 apply (sq_lt_sq₀ (abs_nonneg _) ht.le).mp
 rw [sq_abs]
 exact lt_of_le_of_lt g hu

#print axioms sharp_order20
#print axioms anchor_loss20
#print axioms isolated20
#print axioms window20
#print axioms off_band20
#print axioms endpoint_limit20
end
end LimitPath
