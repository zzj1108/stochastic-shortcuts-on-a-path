import Boundary26
set_option autoImplicit false
set_option maxHeartbeats 6000000
namespace LimitPath
noncomputable section
variable {a b c x y z t p r : ℝ} {u v : Trio}
variable {h q s d : ℝ} {i j k : Fin 3}
variable {w : Vec3} {l m : Fin 3}
open Filter Topology


theorem interior26 (hp : Tiny p) (l : 0≤t) (m : t≤1) (g : 501760064*p≤V^2*(1-t)) :
    ¬ Stable24 p (V*t) (G26 t) := by
  have b:=correction26 hp l m
  have h0:=g.trans (signs26 l m).1
  rw [stable_iff24 hp.1 (mul_nonneg param.2.2.2.2.1.le l),lt_div_iff₀ (pow_pos hp.1 3)]
  exact not_lt.mpr (by linarith only [abs_le.mp b,mul_le_mul_of_nonneg_right h0 (pow_nonneg hp.1.le 4)])

theorem saturated26 (g : V≤s) :
    ∀ᶠ p : ℝ in 𝓝[>] 0, capValue24 p (s*p)=bestValue24 p := by
  filter_upwards [small26,gap26_limit (c:=0) lambda_neg26.ne'] with p hp h0
  obtain ⟨u,o⟩:=best_exists 3 p
  obtain ⟨a,x,y,z,_,k0⟩:=normalize_triple hp o
  have f : z-y≤s*p:=by
    have h1:=not_lt.mp (mt (h0 a x y z k0).2.mp (not_lt.mpr lambda_neg26.le))
    linarith only [h1,mul_le_mul_of_nonneg_right g hp.1.le]
  have b : BestCap24 (triple a x y z) p (s*p):=
    ⟨block26 k0 f,fun v h1=>k0.best.2 v h1.1⟩
  rw [cap_val24 b,best_val24 k0.best]

theorem eq26 (hs : 0≤s) :
    ∀ᶠ p : ℝ in 𝓝[>] 0, ¬ Stable24 p s (frontier24 s) := by
  rcases lt_or_ge s V with l|l
  · have v:=param.2.2.2.2.1
    let t:=s/V
    have m : t<1:=(div_lt_one v).mpr l
    have m0 : 0≤t:=div_nonneg hs v.le
    have h0 : 0<V^2*(1-t)/501760064:=by have :=sub_pos.mpr m;positivity
    filter_upwards [small26,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds h0)] with p hp g
    change p<V^2*(1-t)/501760064 at g
    have a0:=interior26 hp m0 m.le (by linarith only [g])
    have e : frontier24 s=G26 t:=by rw [interior_price24 l.le,←coeff24.2.1];rfl
    rw [e,←show V*t=s by unfold t;field_simp]
    exact a0
  · filter_upwards [small26,saturated26 l] with p hp g
    rw [stable_iff24 hp.1 hs,saturation24 l,g,sub_self,zero_div]
    exact lt_irrefl _

theorem complete26 (hs : 0≤s) (b : ℝ) :
    ∀ᶠ p : ℝ in 𝓝[>] 0, Stable24 p s b ↔ b<frontier24 s := by
  by_cases e : b=frontier24 s
  · subst b
    filter_upwards [eq26 hs] with p f
    exact iff_of_false f (lt_irrefl _)
  exact transition24 hs e

theorem quartic_limit26 (l : 0≤t) (m : t≤1) :
    Tendsto (fun p : ℝ=>(capValue24 p (V*t*p)-bestValue24 p-G26 t*p^3)/p^4)
    (𝓝[>] 0) (𝓝 (-H26 t)) := by
  rw [Metric.tendsto_nhds]
  intro ε e
  filter_upwards [small26,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds
    (show 0<ε/501760064 by positivity))] with p hp k0
  change p<ε/501760064 at k0
  rw [Real.dist_eq,abs_lt]
  have t0:=mul_lt_mul_of_pos_right (show 501760064*p<ε by linarith only [k0]) (pow_pos hp.1 4)
  have e0:=abs_le.mp (correction26 hp l m)
  rw [lt_sub_iff_add_lt,sub_lt_iff_lt_add,lt_div_iff₀ (pow_pos hp.1 4),div_lt_iff₀ (pow_pos hp.1 4)]
  constructor <;> linarith only [t0,e0]

#print axioms interior26
#print axioms saturated26
#print axioms complete26
#print axioms quartic_limit26
end
end LimitPath
